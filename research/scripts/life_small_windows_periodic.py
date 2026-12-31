"""Rule out windows in a 3×3 or 4×3 rectangle using periodic exterior witnesses."""

from argparse import ArgumentParser
from functools import lru_cache
from random import Random


parser = ArgumentParser(description=__doc__)
parser.add_argument("--columns", type=int, choices=(3, 4), default=3)
columns = parser.parse_args().columns
window_area = 3 * columns
width = 6
size = width * width
board_mask = (1 << size) - 1
first_column = sum(1 << (row * width) for row in range(width))
last_column = first_column << (width - 1)
first_row = (1 << width) - 1
last_row = first_row << (size - width)
offsets = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]
neighbors = [tuple(((y + dy) % width) * width + (x + dx) % width for dx, dy in offsets)
             for y in range(width) for x in range(width)]
embedded = [sum(1 << ((i // columns) * width + i % columns)
                for i in range(window_area) if mask >> i & 1)
            for mask in range(1 << window_area)]


def down(board):
    return ((board << width) & board_mask) | (board >> (size - width))


def up(board):
    return (board >> width) | ((board & first_row) << (size - width))


def step(board):
    east = ((board & ~last_column) << 1) | ((board & last_column) >> (width - 1))
    west = ((board & ~first_column) >> 1) | ((board & first_column) << (width - 1))
    low = mid = high = top = 0
    for cells in (east, down(east), up(east), west, down(west), up(west), down(board), up(board)):
        carry = low & cells
        low ^= cells
        carry2 = mid & carry
        mid ^= carry
        top ^= high & carry2
        high ^= carry2
    return mid & ~(high | top) & (low | board)


@lru_cache(maxsize=65536)
def scalar_step(board):
    next_board = 0
    for i, adjacent in enumerate(neighbors):
        count = sum((board >> j) & 1 for j in adjacent)
        if count == 3 or (count == 2 and (board >> i) & 1):
            next_board |= 1 << i
    return next_board


def escape_length(initial, window, live, update):
    """A repeated state certifies that all future states have been checked."""
    seen = set()
    board = update(initial)
    while board not in seen:
        if board & window == live:
            return None
        seen.add(board)
        board = update(board)
    return len(seen)


random = Random(26396)
count = longest = max_attempts = 0
for mask in range(1, 1 << window_area):
    window = embedded[mask]
    pattern = mask
    while pattern:
        live = embedded[pattern]
        for attempt in range(1, 10001):
            initial = (random.getrandbits(size) & ~window) | live
            length = escape_length(initial, window, live, step)
            if length is not None:
                assert escape_length(initial, window, live, scalar_step) == length
                longest = max(longest, length)
                max_attempts = max(max_attempts, attempt)
                count += 1
                break
        else:
            raise RuntimeError(f"No witness found for window {mask}, live set {pattern}")
        pattern = (pattern - 1) & mask

assert count == 3**window_area - 2**window_area
print(f"Verified {count} periodic exterior witnesses, longest orbit {longest}, max attempts {max_attempts}")
