"""Exhaust local improvements to the published 73-word ternary covering code."""

from itertools import combinations


code = [
    7, 20, 37, 48, 59, 69, 93, 94, 95, 105, 108, 110, 133, 135, 136,
    161, 165, 180, 197, 199, 206, 215, 227, 238, 241, 243, 252, 267, 274, 284,
    290, 296, 302, 310, 313, 316, 332, 343, 355, 366, 389, 399, 421, 428, 436,
    450, 465, 470, 503, 508, 519, 523, 545, 558, 570, 585, 604, 617, 620, 628,
    632, 637, 646, 649, 650, 660, 663, 677, 687, 700, 703, 714, 728,
]
weights = [3**i for i in range(6)]
neighbors = [[x] + [x + (d - x // w % 3) * w for w in weights
                    for d in range(3) if d != x // w % 3] for x in range(729)]
balls = [sum(1 << y for y in adjacent) for adjacent in neighbors]
support = [sum(1 << i for i, c in enumerate(code) if x in neighbors[c])
           for x in range(729)]
assert len(code) == len(set(code)) == 73 and all(support)
groups = {}
for x, mask in enumerate(support):
    groups[mask] = groups.get(mask, 0) | (1 << x)


def repair(uncovered, budget):
    if not uncovered:
        return ()
    if uncovered.bit_count() > 13 * budget:
        return None
    x = (uncovered & -uncovered).bit_length() - 1
    candidates = sorted(neighbors[x], key=lambda c: -(balls[c] & uncovered).bit_count())
    for c in candidates:
        tail = repair(uncovered & ~balls[c], budget - 1)
        if tail is not None:
            return (c,) + tail
    return None


if __name__ == "__main__":
    bits = [1 << i for i in range(len(code))]
    for size in range(1, 5):
        checked = 0
        for chosen in combinations(bits, size):
            holes = 0
            for k in range(1, size + 1):
                for owners in combinations(chosen, k):
                    holes |= groups.get(sum(owners), 0)
            if holes.bit_count() <= 13 * (size - 1):
                added = repair(holes, size - 1)
                if added is not None:
                    removed = sum(chosen)
                    result = sorted(set(added) | {c for i, c in enumerate(code) if not (removed >> i & 1)})
                    assert len(result) <= 72 and all(set(adjacent).intersection(result) for adjacent in neighbors)
                    print("FOUND:", result, flush=True)
                    raise SystemExit
            checked += 1
        print(f"Removed {size}: exhausted {checked} choices without improvement", flush=True)
