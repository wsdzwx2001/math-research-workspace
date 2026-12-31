"""Necessary rank residues for fixed perfect powers of A243071."""


def prime_factors(number: int) -> list[int]:
    """Return the distinct prime divisors of a positive odd integer."""
    factors = []
    divisor = 3
    while divisor * divisor <= number:
        if number % divisor == 0:
            factors.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor += 2
    if number > 1:
        factors.append(number)
    return factors


def possible_ranks(exponent: int, primes: list[int]) -> list[int]:
    """Use Fermat's theorem modulo each prime divisor of 2**exponent - 1."""
    survivors = []
    for rank in range(exponent):
        orbit_index = (rank - 1) % exponent
        for prime in primes:
            assert (prime - 1) % exponent == 0
            residue = (3 * pow(2, orbit_index, prime) - 1) % prime
            if residue and pow(residue, (prime - 1) // exponent, prime) != 1:
                break
        else:
            survivors.append(rank)
    return survivors


if __name__ == "__main__":
    # For prime exponents, every prime divisor of 2**exponent - 1
    # has 2 of exact multiplicative order exponent.
    for exponent in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        primes = prime_factors((1 << exponent) - 1)
        print(exponent, primes, possible_ranks(exponent, primes))
