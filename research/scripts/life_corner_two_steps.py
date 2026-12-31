"""Exhaust the two-step Life cone at an uppermost rightmost corner."""

from functools import lru_cache
from itertools import product


inside = [(x, y) for x, y in product(range(-2, 3), repeat=2)
          if x < 0 or (x == 0 and y <= 0)]
outside = [(x, y) for x, y in product(range(-2, 3), repeat=2)
           if (x, y) not in inside]
positions = inside + outside
assignments = 1 << len(positions)
full = (1 << assignments) - 1
offsets = [(x, y) for x, y in product(range(-1, 2), repeat=2) if (x, y) != (0, 0)]


@lru_cache(None)
def cell(x, y, time):
    if time == 0:
        run = 1 << positions.index((x, y))
        return (full // ((1 << run) + 1)) << run
    low = mid = high = top = 0
    for dx, dy in offsets:
        neighbor = cell(x + dx, y + dy, time - 1)
        carry = low & neighbor
        low ^= neighbor
        second_carry = mid & carry
        mid ^= carry
        top ^= high & second_carry
        high ^= second_carry
    return mid & ~(high | top) & (low | cell(x, y, time - 1))


bad = (cell(0, 0, 0) ^ cell(0, 0, 1)) & (cell(0, 0, 0) ^ cell(0, 0, 2))
block_size = 1 << len(inside)
for bit in range(len(outside)):
    bad |= bad >> (block_size << bit)
covered = (bad & ((1 << block_size) - 1)).bit_count()
live_corner = cell(0, 0, 0) & ((1 << block_size) - 1)
print(f"{covered} / {block_size} corner interiors can be changed at both steps")
assert covered == 7926
assert bad & live_corner == live_corner
