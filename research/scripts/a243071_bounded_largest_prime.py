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



def extension_bound(root: int, root_value: int) -> int:
    """Bound the number of factors appended to a single prime root."""
    bound = 0
    while 3 * root <= 2 * root_value:
        bound += 1
        root *= 3
        root_value *= 2
    return bound

def three_block_exponents(bound: int) -> list[list[int]]:
    """For each residue of a(m)-1 modulo 243, list possible positive exponents."""
    modulus = 3**5
    exponents = [[] for _ in range(modulus)]
    for e in range(1, bound + 1):
        reduced_modulus = 3 ** min(e, 5)
        required = -pow(2, -e, reduced_modulus) % reduced_modulus
        for residue in range(required, modulus, reduced_modulus):
            exponents[residue].append(e)
    return exponents


def search_three_blocks(largest: int, primes: list[int]) -> tuple[int, int, list[int]]:
    """Branch only over primes >= 5, then check all possible terminal powers of 3."""
    root = primes[largest]
    root_value = (1 << (largest + 1)) - 1
    if root_value < root:
        return 0, 0, []

    bound = extension_bound(root, root_value)

    exponents = three_block_exponents(bound)
    powers_of_three = [3**e for e in range(bound + 1)]
    powers_of_two = [1 << rank for rank in range(largest + 1)]
    prefixes = tested = 0
    fixed_points = []

    def visit(n: int, value: int, rank_limit: int, remaining: int) -> None:
        nonlocal prefixes, tested
        prefixes += 1
        if n == value:
            fixed_points.append(n)
            return

        for e in exponents[(value - 1) % len(exponents)]:
            if e > remaining:
                break
            tested += 1
            candidate = ((value - 1) << e) + 1
            if candidate == n * powers_of_three[e]:
                fixed_points.append(candidate)

        if not remaining:
            return
        twice_plus_one = 2 * value + 1
        for rank in range(2, rank_limit + 1):
            child = n * primes[rank]
            child_value = twice_plus_one - powers_of_two[rank]
            if child_value < child:
                break
            visit(child, child_value, rank, remaining - 1)

    visit(root, root_value, largest, bound)
    return prefixes, tested, fixed_points

TWO_BLOCK_MODULUS = 3**5 * 5**3


def two_block_candidates(root: int, root_value: int, bound: int) -> list[list[tuple[int, int, int]]]:
    """Bucket possible (total exponent, multiplier, offset) by a(m) residue."""
    buckets = [[] for _ in range(TWO_BLOCK_MODULUS)]
    for total in range(1, bound + 1):
        for f in range(total + 1):
            e = total - f
            multiplier = 3**e * 5**f
            if root * multiplier > root_value << total:
                break
            modulus = 3 ** min(e, 5) * 5 ** min(f, 3)
            offset = (1 << (e + 1)) + 1
            required = (3 - offset * pow(2, -total, modulus)) % modulus
            for residue in range(required, TWO_BLOCK_MODULUS, modulus):
                buckets[residue].append((total, multiplier, offset))
    return buckets


def search_two_blocks(largest: int, primes: list[int]) -> tuple[int, int, list[int]]:
    """Branch over primes >= 7, then recover the terminal 3 and 5 powers."""
    if largest < 3:
        return search_three_blocks(largest, primes)
    root = primes[largest]
    root_value = (1 << (largest + 1)) - 1
    if root_value < root:
        return 0, 0, []

    bound = extension_bound(root, root_value)
    buckets = two_block_candidates(root, root_value, bound)
    powers_of_two = [1 << rank for rank in range(largest + 1)]
    prefixes = tested = 0
    fixed_points = []

    def visit(n: int, value: int, rank_limit: int, remaining: int) -> None:
        nonlocal prefixes, tested
        prefixes += 1
        if n == value:
            fixed_points.append(n)
            return
        if not remaining:
            return

        for total, multiplier, offset in buckets[value % TWO_BLOCK_MODULUS]:
            if total > remaining:
                break
            tested += 1
            candidate = ((value - 3) << total) + offset
            if candidate == n * multiplier:
                fixed_points.append(candidate)

        twice_plus_one = 2 * value + 1
        for rank in range(3, rank_limit + 1):
            child = n * primes[rank]
            child_value = twice_plus_one - powers_of_two[rank]
            if child_value < child:
                break
            visit(child, child_value, rank, remaining - 1)

    visit(root, root_value, largest, bound)
    return prefixes, tested, fixed_points

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-rank", type=int, default=1)
    parser.add_argument("--max-rank", type=int, default=30)
    parser.add_argument("--method", choices=("tree", "three-block", "two-block"), default="tree")
    args = parser.parse_args()
    if not 1 <= args.min_rank <= args.max_rank:
        parser.error("require 1 <= --min-rank <= --max-rank")

    primes = first_primes(args.max_rank + 1)
    for largest in range(args.min_rank, args.max_rank + 1):
        if args.method == "tree":
            nodes, deepest, fixed_points = search_largest_rank(largest, primes)
            counts = f"nodes={nodes}, depth={deepest}"
        else:
            search = search_two_blocks if args.method == "two-block" else search_three_blocks
            prefixes, tested, fixed_points = search(largest, primes)
            counts = f"prefixes={prefixes}, tested={tested}"
        print(f"{largest}: p={primes[largest]}, {counts}, fixed={fixed_points}", flush=True)
