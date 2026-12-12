#!/usr/bin/env python3
"""Exact finite checks for the cyclic actions. Standard library, Python 3.10+.

Exponents are measured in Z/h for a stabilizer of order h. This tests the
finite-dimensional embedding and shift calculations, not the infinite theorem.
"""
from itertools import product

def shift(j, h, k):
    return (j // h) * h + (j + k) % h

def check(m, h, n):
    weights = [sum(w) % h for w in product(range(m), repeat=n)]
    assert len(weights) == m**n
    # Each S^k is unitary. Conjugation by v^(m/h) multiplies it by exp(2 pi i k/h).
    for k in range(h):
        assert sorted(shift(j, h, k) for j in range(m)) == list(range(m))
        for j in range(m):
            assert (shift(j, h, k) - j - k) % h == 0
            assert shift(shift(j, h, k), h, -k) == j
    # E_ab tensor S^(weight(b)-weight(a)) is invariant in the next stage.
    # Matrix unit multiplication reduces to the shift product for triples.
    for x, y in product(set(weights), repeat=2):
        for j in range(m):
            out = shift(j,h,y-x)
            assert (x+out-y-j) % h == 0
            if x == y:
                assert out == j
            for z in set(weights):
                assert shift(shift(j,h,z-y),h,y-x) == shift(j,h,z-x)
    # For the full action, v^g X v^(-g) = omega^g X, with nontrivial phase.
    for g in range(1,m):
        assert all(g*(shift(j,m,1)-j) % m == g for j in range(m))

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    count = 0
    for m in range(2,19):
        for h in range(1,m+1):
            if m % h == 0:
                for n in (1,2,3):
                    check(m,h,n)
                    count += 1
    print(f"{count} finite-stage checks passed for 2 <= m <= 18, all stabilizer orders and stages 1 to 3.")
    print("These checks do not establish the infinite-dimensional theorem.")
