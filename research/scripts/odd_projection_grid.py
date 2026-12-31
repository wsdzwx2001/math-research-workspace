"""Search an integer box for a nonempty set with even projections on every line."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, product
from math import gcd

from ortools.sat.python import cp_model


def direction(vector):
    divisor = gcd(*vector)
    if not divisor:
        return None
    if next(value for value in vector if value) < 0:
        divisor = -divisor
    return tuple(value // divisor for value in vector)


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return (b * f - c * e, c * d - a * f, a * e - b * d)


def partitions(points):
    differences = {direction(tuple(b - a for a, b in zip(p, q))) for p, q in combinations(points, 2)}
    normals = {direction(cross(u, v)) for u, v in combinations(sorted(differences), 2)} - {None}

    def fibers(key):
        classes = defaultdict(list)
        for i, p in enumerate(points):
            classes[key(p)].append(i)
        return tuple(sorted(map(tuple, classes.values())))

    result = {fibers(lambda p: cross(u, p)) for u in differences}
    result.update(fibers(lambda p: sum(a * b for a, b in zip(p, u))) for u in normals)
    result.add(tuple((i,) for i in range(len(points))))
    return sorted(result, key=lambda blocks: (len(blocks), blocks))


def search(size, seconds, occupancy):
    points = list(product(*(range(n) for n in size)))
    all_partitions = partitions(points)
    model = cp_model.CpModel()
    chosen = [model.new_bool_var(f"point_{i}") for i in range(len(points))]
    model.add_bool_or(chosen)
    # A counterexample can be translated within the box to touch each of its
    # three lower coordinate faces.
    for axis in range(3):
        model.add_bool_or(chosen[i] for i, p in enumerate(points) if p[axis] == 0)
    parity = {}
    if not occupancy:
        model.add_bool_xor([chosen[0].Not(), *chosen[1:]])
    for blocks in all_partitions:
        for fiber in blocks:
            if fiber in parity or (len(fiber) == 1 and not occupancy):
                continue
            values = [chosen[i] for i in fiber]
            if occupancy:
                hit = values[0] if len(fiber) == 1 else model.new_bool_var(f"occupied_{len(parity)}")
                if len(fiber) > 1:
                    model.add_max_equality(hit, values)
                parity[fiber] = hit
                continue
            loss = model.new_bool_var(f"loss_{len(parity)}")
            if len(fiber) == 2:
                model.add_min_equality(loss, values)
            else:
                hit = model.new_bool_var(f"occupied_{len(parity)}")
                model.add_max_equality(hit, values)
                model.add_bool_xor([loss.Not(), hit, *values])
            parity[fiber] = loss
        terms = [parity[fiber] for fiber in blocks if fiber in parity]
        if terms:
            first, *rest = terms
            model.add_bool_xor([first.Not(), *rest])
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    print(size, len(points), len(all_partitions), solver.status_name(status), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        selected = {i for i, var in enumerate(chosen) if solver.value(var)}
        assert selected and all(
            sum(bool(selected.intersection(block)) for block in blocks) % 2 == 0
            for blocks in all_partitions
        )
        print("COUNTEREXAMPLE:", [points[i] for i in sorted(selected)], flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("size", nargs=3, type=int)
    parser.add_argument("--seconds", type=float, default=15)
    parser.add_argument("--occupancy", action="store_true", help="encode parity of occupied fibers")
    options = parser.parse_args()
    search(options.size, options.seconds, options.occupancy)
