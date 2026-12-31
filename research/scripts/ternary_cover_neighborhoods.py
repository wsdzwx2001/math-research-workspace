"""Look for 72 ternary words by solving larger neighborhoods of a 73-word cover."""

from argparse import ArgumentParser
from collections import Counter
from random import Random

from ortools.sat.python import cp_model

from ternary_cover_local import code, neighbors, weights


parser = ArgumentParser(description=__doc__)
parser.add_argument("--large", action="store_true")
args = parser.parse_args()
sizes = (42, 48, 54, 60, 64, 68) if args.large else (12, 20, 28, 36)
random = Random(187862)
summary = Counter()
for i in range(18 if args.large else 32):
    center = random.randrange(729)
    size = sizes[i % len(sizes)]
    if i // len(sizes) % 2:
        removed = set(random.sample(code, size))
    else:
        removed = set(sorted(code, key=lambda c: (
            sum(c // w % 3 != center // w % 3 for w in weights), random.random(),
        ))[:size])
    fixed = set(code) - removed
    holes = [adjacent for adjacent in neighbors if fixed.isdisjoint(adjacent)]
    candidates = sorted({c for adjacent in holes for c in adjacent})
    model = cp_model.CpModel()
    take = {c: model.new_bool_var(f"word_{c}") for c in candidates}
    for adjacent in holes:
        model.add_bool_or(take[c] for c in adjacent)
    model.add(sum(take.values()) <= size - 1)
    for c in candidates:
        model.add_hint(take[c], int(c in removed))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    solver.parameters.max_time_in_seconds = 5 if args.large else 3
    result = solver.solve(model)
    summary[solver.status_name(result)] += 1
    if result in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        cover = fixed | {c for c in candidates if solver.value(take[c])}
        assert len(cover) <= 72
        assert all(not cover.isdisjoint(adjacent) for adjacent in neighbors)
        print("FOUND:", sorted(cover), flush=True)
        break
    print(i + 1, size, len(holes), len(candidates), solver.status_name(result), flush=True)
print(dict(summary), flush=True)
