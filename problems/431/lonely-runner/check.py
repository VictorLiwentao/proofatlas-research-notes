"""Exact checks for the prime-square argument in README.md. Python 3.8+."""

from fractions import Fraction
from itertools import combinations
from math import isqrt


def distance_numerator(value, denominator):
    residue = value % denominator
    return min(residue, denominator - residue)


def grid_score(speeds, denominator):
    numerator = max(
        min(distance_numerator(k * v, denominator) for v in speeds)
        for k in range(denominator // 2 + 1)
    )
    return Fraction(numerator, denominator)


def primes_up_to(bound):
    return [
        p for p in range(3, bound + 1, 2)
        if all(p % divisor for divisor in range(3, isqrt(p) + 1, 2))
    ]


def blocker_graph(p, speed):
    modulus = p * p
    neighbors = [set() for _ in range(p)]
    inverse = pow(speed, -1, modulus)
    for small_residue in range(1, p):
        k = small_residue * inverse % modulus
        high, low = divmod(k, p)
        inverse_low = pow(low, -1, p)
        first = -high * inverse_low % p
        second = (-high - 1) * inverse_low % p
        assert first != second and second not in neighbors[first]
        neighbors[first].add(second)
        neighbors[second].add(first)
    return neighbors


def check_triangle_theorem(p):
    # Multiplication by 1+h*p permutes the baseline blockers by j -> j+h.
    # These p-1 representatives therefore cover all unit speeds modulo p^2.
    for speed in range(1, p):
        graph = blocker_graph(p, speed)
        assert all(
            not (graph[i] & graph[j])
            for i in range(p) for j in graph[i]
        ), (p, speed)


def check_obstruction(p):
    modulus = p * p
    missing = (0, 1, 2, 4)
    exceptional = (2 * (1 + p), 2 * (1 + 2 * p))
    for i, j in combinations(missing, 2):
        small = pow(i - j, -1, p)
        k = small * (1 - i * p) % modulus
        assert (1 + i * p) * k % modulus == small
        assert (1 + j * p) * k % modulus == modulus + small - p
        assert any(distance_numerator(speed * k, modulus) < p
                   for speed in exceptional)
    speeds = [1 + j * p for j in range(p) if j not in missing]
    speeds.extend([p, *exceptional])
    lifted = [modulus + v for v in speeds]
    assert len(set(lifted)) == p - 1
    assert all(distance_numerator(v, 3 * modulus) >= modulus for v in lifted)
    if p <= 43:
        assert grid_score(lifted, modulus) < Fraction(1, p)


def main():
    primes = primes_up_to(251)
    for p in primes:
        check_triangle_theorem(p)
        if p % 6 == 1:
            check_obstruction(p)
    six = [1, 5, 6, 7, 19, 20]
    assert grid_score(six, 49) == Fraction(6, 49)
    assert min(distance_numerator(6 * v, 13) for v in six) == 3
    print(f"Triangle check passed for all {len(primes)} odd primes through 251.")
    print("Six exceptional edge checks and continuous witnesses passed for "
          f"all {sum(p % 6 == 1 for p in primes)} tested primes congruent to 1 mod 6.")
    print("Full finite-grid obstruction verified independently for p <= 43.")
    print("Six-speed example: best over denominator 49 is 6/49; at 6/13 it attains 3/13.")


if __name__ == "__main__":
    main()
