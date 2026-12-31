"""Search q=2 fixed-order witnesses among prefixes of F_3 affine lines.

The DP checks every one of the 9! global orders without enumerating them.
This is finite exploratory evidence, not a Lean proof or a q-uniform result.
"""
from random import Random

P = 3
N = P * P
lines = []
for slope in range(P):
    for intercept in range(P):
        lines.append([x * P + (slope*x + intercept) % P for x in range(P)])
for x in range(P):
    lines.append([x * P + y for y in range(P)])

def concepts(rng):
    out = {0}
    orders = []
    for line in lines:
        line = line[:]
        rng.shuffle(line)
        orders.append(line)
        mask = 0
        for x in line:
            mask |= 1 << x
            out.add(mask)
    return sorted(out), orders

def test(rows):
    # diff[x][b] contains exactly the coordinates on which two concepts
    # with label b at x can disagree.
    diff = [[0, 0] for _ in range(N)]
    for x in range(N):
        for b in range(2):
            group = [h for h in rows if (h >> x) & 1 == b]
            if group:
                union, inter = 0, (1 << N) - 1
                for h in group:
                    union |= h
                    inter &= h
                diff[x][b] = union ^ inter
    # reachable suffixes are produced by an order containing no node at
    # which both labels can lead to a second mistake in that suffix.
    reachable = {(1 << N) - 1: ()}
    for size in range(N, 0, -1):
        for mask, prefix in list(reachable.items()):
            if mask.bit_count() != size:
                continue
            for x in range(N):
                if not (mask >> x) & 1:
                    continue
                tail = mask ^ (1 << x)
                if (diff[x][0] & tail) and (diff[x][1] & tail):
                    continue
                reachable.setdefault(tail, prefix + (x,))
    return (0 not in reachable), reachable.get(0)

if __name__ == '__main__':
    rng = Random(731)
    for trial in range(10000):
        rows, orders = concepts(rng)
        ok, bad = test(rows)
        if ok:
            print('witness trial', trial, 'concepts', len(rows))
            print('line orders:', orders)
            break
    else:
        print('no witness in 10000 trials; last avoiding order:', bad)
