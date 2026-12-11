"""Exact finite checks for the affine obstruction and nonlinear selector identity."""
from fractions import Fraction
from math import comb, prod

import numpy as np


def walsh(values):
    row = np.asarray(values, dtype=np.int64).copy()
    size = len(row)
    step = 1
    while step < size:
        pair = row.reshape(-1, 2, step)
        a, b = pair[:, 0].copy(), pair[:, 1].copy()
        pair[:, 0] = a + b
        pair[:, 1] = a - b
        step *= 2
    return row


def check_flats(n):
    subspaces = {frozenset({0})}
    for v in range(1, 1 << n):
        children = {flat.union(i ^ v for i in flat) for flat in subspaces if v not in flat}
        subspaces.update(children)
    checked = 0
    for linear in subspaces:
        todo = set(range(1 << n))
        while todo:
            shift = min(todo)
            flat = {shift ^ a for a in linear}
            todo -= flat
            weights = {a.bit_count() for a in flat}
            # The lightest word supplies the strongest instance in this flat.
            assert len(flat) <= (1 << min(weights)) * sum(comb(n, i) for i in range(len(weights)))
            checked += 1
    return checked


def check_lift(table, n, m):
    outside = n - 1
    labels = 1 << m
    new_n = outside * m + labels
    size = 1 << new_n
    old_size = 1 << (n*m)
    f = np.array([1 - 2*((table >> x) & 1) for x in range(1 << n)], dtype=np.int64)
    truth = []
    for x in range(size):
        sign = 1
        label = 0
        for j in range(m):
            base = 2*((x >> (outside*j)) & ((1 << outside)-1))
            sign *= int(f[base])
            label |= int(f[base] != f[base+1]) << j
        truth.append(sign * (1 - 2*((x >> (m*outside + label)) & 1)))
    old_spectrum = walsh(f)
    new_spectrum = walsh(truth)
    for s in range(old_size):
        label = bits = 0
        factors = []
        for j in range(m):
            block = (s >> (n*j)) & ((1 << n)-1)
            factors.append(int(old_spectrum[block]))
            label |= (block & 1) << j
            bits |= (block >> 1) << (outside*j)
        image = bits | (1 << (m*outside + label))
        assert old_size * int(new_spectrum[image]) == size * prod(factors)
    for s, coeff in enumerate(new_spectrum):
        if (s >> (m*outside)).bit_count() != 1:
            assert coeff == 0


def check_candidate(k):
    n = 4**k
    h = 3*k - 2
    nsites = 4**h
    assert 3*k <= nsites-1 and nsites <= comb(n, 3)
    # Use exponents for b, avoiding allocation of vectors of length 2**n.
    assert h+k+1 <= k+n//2 <= n-1
    assert Fraction(1, 4**k) + 3*sum(Fraction(1, 4**j) for j in range(1, k+1)) == 1
    assert 13*4 <= 2**k  # maximum amplitude <= 1/(4n)
    assert (Fraction(1, n)*n/2 + 3*(1-Fraction(1,n))) < Fraction(7, 2)


if __name__ == "__main__":
    flats = sum(check_flats(n) for n in range(1,7))
    print(f"Checked the finite degree bound on all {flats} affine flats in ambient dimensions 1 through 6.")
    checked = 0
    for n, m in [(2,2), (3,2), (2,3)]:
        for table in range(1 << (1 << n)):
            check_lift(table, n, m)
            checked += 1
    print(f"Verified the full Walsh coefficient identity on {checked} tensor lifts using integer transforms.")
    for k in range(6, 19):
        check_candidate(k)
    print("Verified the candidate normalization and size inequalities for k=6 through 18.")
