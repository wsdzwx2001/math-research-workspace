"""Validate the shared A243071 scan ledger and find the first uncovered rank."""

import argparse
import csv
from pathlib import Path
import re

from a243071_bounded_factors import first_primes

TASK_ID = "L-oeis-a243071"
DEFAULT_LEDGER = Path(__file__).resolve().parents[2] / "handoff" / "A243071-扫描进度.csv"


def largest_rank_of_odd(n: int, primes: list[int]) -> int:
    if n < 3 or n % 2 == 0:
        raise ValueError(f"invalid odd fixed point: {n}")
    for rank, prime in enumerate(primes[1:], 1):
        while n % prime == 0:
            n //= prime
        if n == 1:
            return rank
    raise ValueError("reported fixed point has a prime factor beyond the ledger")


def coverage(ledger: Path, statement_sha256: str) -> tuple[int, list[int], list[int]]:
    """Return the contiguous upper bound, missing ranks, and referenced primes."""
    if not re.fullmatch(r"[0-9a-f]{64}", statement_sha256):
        raise ValueError("expected a lowercase 64-digit statement SHA-256")
    with ledger.open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f))
    rows = [row for row in rows if row["statement_sha256"] == statement_sha256]
    if not rows:
        raise ValueError("no completed scans for the specified frozen statement")

    upper = max(int(row["last_rank"]) for row in rows)
    if upper < 1:
        raise ValueError("the ledger has no positive rank")
    primes = first_primes(upper + 2)
    results: dict[int, set[int]] = {}
    for row in rows:
        first, last = int(row["first_rank"]), int(row["last_rank"])
        if row["task_id"] != TASK_ID or not row["method"].strip():
            raise ValueError("each row requires the A243071 task ID and a method")
        if not 1 <= first <= last or primes[last] != int(row["last_prime"]):
            raise ValueError(f"invalid inclusive rank interval: {first}-{last}")
        points: dict[int, set[int]] = {}
        reported = row["odd_fixed_points"].strip()
        if reported != "none":
            if not reported:
                raise ValueError("each row must explicitly report its odd fixed points")
            for fixed in map(int, reported.split()):
                rank = largest_rank_of_odd(fixed, primes)
                if not first <= rank <= last:
                    raise ValueError(f"fixed point {fixed} lies outside ranks {first}–{last}")
                points.setdefault(rank, set()).add(fixed)
        for rank in range(first, last + 1):
            found = points.get(rank, set())
            if results.setdefault(rank, found) != found:
                raise ValueError(f"conflicting fixed-point lists at rank {rank} (prime {primes[rank]})")

    missing = [rank for rank in range(1, upper + 1) if rank not in results]
    contiguous = missing[0] - 1 if missing else upper
    return contiguous, missing, primes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statement-sha256", required=True, help="Hash from the current official task lookup.")
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER)
    args = parser.parse_args()
    try:
        last, gaps, primes = coverage(args.ledger, args.statement_sha256)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))
    if last:
        print(f"Continuous coverage: ranks 1-{last} (largest prime {primes[last]}).")
    else:
        print("Continuous coverage: none.")
    if gaps:
        print("Uncovered ranks before the last completed shard:", ", ".join(map(str, gaps)))
    print(f"Next uncovered rank: {last + 1} (prime {primes[last + 1]}).")
