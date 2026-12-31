"""Search all odd A243071 fixed points with a bounded largest prime rank."""

import argparse

from a243071_bounded_factors import first_primes


def search_largest_rank(largest: int, primes: list[int]) -> tuple[int, int, list[int]]:
    """Visit exactly the descending prime extensions with a(n) >= n."""
    powers_of_two = [1 << rank for rank in range(largest + 1)]
    nodes = deepest = 0
    fixed_points = []

    def visit(n: int, value: int, rank_limit: int, depth: int) -> None:
        nonlocal nodes, deepest
        nodes += 1
        deepest = max(deepest, depth)
        if n == value:
            fixed_points.append(n)
            return

        twice_plus_one = 2 * value + 1
        for rank in range(1, rank_limit + 1):
            child = n * primes[rank]
            child_value = twice_plus_one - powers_of_two[rank]
            if child_value < child:
                break
            visit(child, child_value, rank, depth + 1)

    root = primes[largest]
    root_value = 2 * powers_of_two[largest] - 1
    if root <= root_value:
        visit(root, root_value, largest, 1)
    return nodes, deepest, fixed_points


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-rank", type=int, default=1)
    parser.add_argument("--max-rank", type=int, default=30)
    args = parser.parse_args()
    if not 1 <= args.min_rank <= args.max_rank:
        parser.error("require 1 <= --min-rank <= --max-rank")

    primes = first_primes(args.max_rank + 1)
    for largest in range(args.min_rank, args.max_rank + 1):
        nodes, deepest, fixed_points = search_largest_rank(largest, primes)
        print(f"{largest}: p={primes[largest]}, nodes={nodes}, depth={deepest}, fixed={fixed_points}", flush=True)
