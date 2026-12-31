"""Search orbit-invariant ternary six-word covers of radius one and size 72."""

from ortools.sat.python import cp_model

from ternary_cover_local import neighbors, weights


digits = [tuple(x // w % 3 for w in weights) for x in range(729)]


def encode(word):
    return sum(d * w for d, w in zip(word, weights))


def permute(word, cycles):
    result = list(word)
    for cycle in cycles:
        for source, target in zip(cycle, cycle[1:] + cycle[:1]):
            result[target] = word[source]
    return result


def orbit_search(label, operation):
    orbit_of = {}
    orbits = []
    for x in range(729):
        if x not in orbit_of:
            orbit = []
            while x not in orbit_of:
                orbit_of[x] = len(orbits)
                orbit.append(x)
                x = encode(operation(digits[x]))
            orbits.append(orbit)
    model = cp_model.CpModel()
    selected = [model.new_bool_var(f"orbit_{i}") for i in range(len(orbits))]
    model.add(sum(len(orbit) * var for orbit, var in zip(orbits, selected)) == 72)
    for orbit in orbits:
        model.add_bool_or(selected[j] for j in sorted({orbit_of[x] for x in neighbors[orbit[0]]}))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    solver.parameters.max_time_in_seconds = 5
    status = solver.solve(model)
    print(label, len(orbits), solver.status_name(status), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        cover = {x for orbit, var in zip(orbits, selected) if solver.value(var) for x in orbit}
        assert len(cover) == 72 and all(not cover.isdisjoint(adjacent) for adjacent in neighbors)
        print("FOUND:", sorted(cover), flush=True)
        raise SystemExit


for count in range(1, 7):
    orbit_search(f"translation weight {count}",
                 lambda word: [(d + (i < count)) % 3 for i, d in enumerate(word)])
for cycles, tail in [(((0, 1, 2),), 3), (((0, 1, 2), (3, 4, 5)), 6)]:
    for count in range(7 - tail):
        def transform(word):
            moved = permute(word, cycles)
            return [(d + (tail <= i < tail + count)) % 3 for i, d in enumerate(moved)]
        orbit_search(f"{len(cycles)} coordinate cycles and translation weight {count}", transform)
