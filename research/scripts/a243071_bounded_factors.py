"""Exclude A243071 odd fixed points with a bounded number of prime factors."""

import argparse
from bisect import bisect_left, bisect_right
from itertools import count


def rank_cutoff(factor_count: int) -> int:
    """All ranks at or above the cutoff fail the Rosser–Schoenfeld bound."""
    degree = 2 * factor_count
    for rank in count(5):
        prime_bound = (rank + 1) ** degree
        if (
            prime_bound < 1 << (rank + factor_count - 1)
            and (rank + 2) ** degree <= 2 * prime_bound
        ):
            return rank
    raise AssertionError("Unreachable: exponential growth beats a fixed power.")


def first_primes(length: int) -> list[int]:
    primes = [2]
    for candidate in count(3, 2):
        if all(candidate % prime for prime in primes if prime * prime <= candidate):
            primes.append(candidate)
            if len(primes) == length:
                return primes
    raise AssertionError("Unreachable: there are infinitely many primes.")


def search(factor_count: int, primes: list[int], cutoff: int) -> tuple[int, int, list[int]]:
    """Return the largest active rank, leaf count, and any fixed points."""
    prime_powers = [[p**e for p in primes] for e in range(factor_count + 1)]
    twos = [1 << r for r in range(len(primes))]
    weights = [(1 << e) - 1 for e in range(factor_count + 1)]
    last_rank = leaves = 0
    fixed = []

    for rank in range(1, cutoff):
        if prime_powers[factor_count][rank] < 1 << (rank + factor_count - 1):
            continue
        last_rank = rank
        target = (1 << (rank + factor_count)) - 1

        def visit(remaining: int, limit: int, product: int, zero_sum: int) -> None:
            nonlocal leaves
            choices = range(1, limit + 1)
            goal = target - zero_sum
            # If the whole missing sum fits below the prefix product,
            # its remainder recovers all missing bit positions at once.
            if weights[remaining] * twos[limit] < product:
                leaves += 1
                quotient, remainder = divmod(goal, product)
                if remainder.bit_count() != remaining:
                    return
                missing_product = 1
                for index in range(remaining):
                    bit = remainder & -remainder
                    rank = bit.bit_length() - 1 - index
                    if not 1 <= rank <= limit:
                        return
                    missing_product *= primes[rank]
                    remainder -= bit
                if missing_product == quotient:
                    fixed.append(product * missing_product)
                return

            if remaining == 1:
                leaves += 1
                index = bisect_left(choices, goal, key=lambda r: product * primes[r] + twos[r])
                if index < len(choices):
                    r = choices[index]
                    if product * primes[r] + twos[r] == goal:
                        fixed.append(product * primes[r])
                return

            # Assign the largest remaining rank first. For each choice r, the
            # other ranks all lie between 1 and r. Both bounds increase in r.
            first = bisect_left(
                choices, goal,
                key=lambda r: product * prime_powers[remaining][r] + weights[remaining] * twos[r],
            )
            past_last = bisect_right(
                choices, goal,
                key=lambda r: (
                    product * primes[r] * prime_powers[remaining - 1][1]
                    + (twos[r] << (remaining - 1))
                    + 2 * weights[remaining - 1]
                ),
            )
            for r in choices[first:past_last]:
                visit(remaining - 1, r, product * primes[r], zero_sum + (twos[r] << (remaining - 1)))

        visit(factor_count - 1, rank, primes[rank], 0)

    return last_rank, leaves, fixed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-factors", type=int, default=2)
    parser.add_argument("--max-factors", type=int, default=8)
    args = parser.parse_args()
    if not 2 <= args.min_factors <= args.max_factors:
        parser.error("require 2 <= --min-factors <= --max-factors")

    cutoffs = {k: rank_cutoff(k) for k in range(args.min_factors, args.max_factors + 1)}
    primes = first_primes(max(cutoffs.values()))
    for k, cutoff in cutoffs.items():
        last_rank, leaves, fixed = search(k, primes[:cutoff], cutoff)
        print(f"{k}: cutoff={cutoff}, last_rank={last_rank}, leaves={leaves}, fixed={fixed}", flush=True)
