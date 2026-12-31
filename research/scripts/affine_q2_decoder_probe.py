"""Find and exhaustively verify a decoder for one 9-point affine class.

Requires OR-Tools on PYTHONPATH. This is a q=2 finite experiment only.
"""
from random import Random
from itertools import combinations
from ortools.sat.python import cp_model
from affine_order_q2_probe import concepts, N

rows, _ = concepts(Random(731))
full = (1 << N) - 1
messages = []
for i, j in combinations(range(N), 2):
    for a in range(2):
        for b in range(2):
            pos = (a << i) | (b << j)
            neg = ((1-a) << i) | ((1-b) << j)
            fits = [h for h in rows if h & pos == pos and not h & neg]
            if fits:
                messages.append((pos, neg, fits))

model = cp_model.CpModel()
choice = {}
for i, (_, _, fits) in enumerate(messages):
    vs = []
    for h in fits:
        v = model.new_bool_var(f'm{i}h{h}')
        choice[i, h] = v
        vs.append(v)
    model.add_exactly_one(vs)

samples = set()
for h in rows:
    for domain in range(1 << N):
        if domain.bit_count() >= 3:
            samples.add((h & domain, (~h) & domain & full))
for pos, neg in samples:
    hits = []
    for i, (mp, mn, fits) in enumerate(messages):
        if mp & pos != mp or mn & neg != mn:
            continue
        hits.extend(choice[i, h] for h in fits if h & pos == pos and not h & neg)
    model.add_bool_or(hits)

solver = cp_model.CpSolver()
solver.parameters.max_time_in_seconds = 30
solver.parameters.num_search_workers = 4
status = solver.solve(model)
print('status:', solver.status_name(status), 'messages:', len(messages), 'samples:', len(samples))
if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    decoder = {i: next(h for h in fits if solver.value(choice[i, h]))
               for i, (_, _, fits) in enumerate(messages)}
    for pos, neg in samples:
        assert any(mp & pos == mp and mn & neg == mn and
                   decoder[i] & pos == pos and not decoder[i] & neg
                   for i, (mp, mn, _) in enumerate(messages))
    print('verified all realizable samples; decoder follows:')
    for i, (pos, neg, _) in enumerate(messages):
        print(pos, neg, decoder[i])
