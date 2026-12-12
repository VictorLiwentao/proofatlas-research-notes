#!/usr/bin/env python3
"""Exact checks for the affine-slice counterexample. Python 3.10+, standard library.

Run python3 verify.py or python3 verify.py --matrix. No floating point is used.
The graph is specified literally, independently of the block formula in the paper.
"""
from collections import Counter
from itertools import combinations
from math import comb, prod
import sys

# Rows and columns are numbered from 0. Dots are absent edges.
MATRIX = """\
BBBRRR......
.RBRRR......
BBBRRR......
...BBBRRR...
....RBRRR...
...BBBRRR...
......BBRRRR
.......RBRRR
......BBRRRR
RRR......BBR
RRR.......RB
RRR......BBR""".splitlines()
N = len(MATRIX)
K = 2


def check_graph():
    assert N == 12 and all(len(row) == N and set(row) <= set("BR.") for row in MATRIX)
    assert sum(row.count("R") for row in MATRIX) == 44
    assert sum(row.count("B") for row in MATRIX) == 24
    for i in range(N):
        for j in range(N):
            a, r = divmod(i, 3)
            b, c = divmod(j, 3)
            expect = "."
            if (a + 1) % 4 == b:
                expect = "R"
            if a == b and (r, c) != (1, 0):
                red = (r, c) == (1, 1) or (a >= 2 and r != 1 and c == 2)
                expect = "R" if red else "B"
            assert MATRIX[i][j] == expect
    # Direct enumeration of all Hall inequalities, including large subsets.
    for mat in (MATRIX, list(zip(*MATRIX))):
        nbr = [sum(1 << j for j, c in enumerate(row) if c != ".") for row in mat]
        for s in range(1, 1 << N):
            u = 0
            for i in range(N):
                if s >> i & 1:
                    u |= nbr[i]
            assert u.bit_count() >= min(N, s.bit_count() + 3)
    print("12 + 12 vertices, 68 edges. All 8,190 nonempty Hall tests passed (slack 3, capped at 12).")


def matchings(prefix=(), used=0, cost=0):
    """Enumerate directly without imposing restrictions on inter-block edges."""
    i = len(prefix)
    if i == N:
        yield cost, prefix
        return
    for j, color in enumerate(MATRIX[i]):
        new_cost = cost + int(color == "R")
        if color != "." and not (used >> j & 1) and new_cost <= K:
            yield from matchings(prefix + (j,), used | 1 << j, new_cost)


def sign(p):
    return (-1) ** sum(i > j for i, j in combinations(p, 2))


def mul(p, q):
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i+j] += x*y
    return a


def term(p, labels):
    a = [sign(p)]
    for i, j in enumerate(p):
        a = mul(a, [comb(j, k) * labels[i] ** (j-k) for k in range(j+1)])
    return a


def coefficient(perms, labels):
    a = [0] * (1 + N * (N-1) // 2)
    for p in perms:
        b = term(p, labels)
        assert len(b) == len(a)
        for j, v in enumerate(b):
            a[j] += v
    return a


def check_determinant():
    counts = Counter()
    perms = []
    for k, p in matchings():
        counts[k] += 1
        if k == K:
            perms.append(p)
    assert counts == {0: 16, 1: 32, 2: 48}
    assert tuple(range(N)) not in perms  # it has cost 4
    witness = (0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10)
    assert witness in perms
    print("Numbers of perfect matchings at costs 0, 1, 2:", [counts[i] for i in range(3)])
    print("One exact-two permutation:", witness)
    labels = list(range(N))
    a = coefficient(perms, labels)
    assert a == [0] * 67
    # Compute contributions separately. Their nonzero polynomials cancel.
    groups = {key: [] for key in ((1, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2))}
    for p in perms:
        profile = tuple(sum(MATRIX[i][p[i]] == "R" for i in range(j, j+3))
                        for j in range(0, N, 3))
        groups[profile].append(p)
    g, h, k = [coefficient(ps, labels) for ps in groups.values()]
    assert all(len(ps) == 16 for ps in groups.values())
    assert h == k and any(h) and g == [-2*v for v in h]
    print("All 67 coefficients vanish over Z. Three nonzero profile contributions have ratio -2 : 1 : 1.")
    labels[0], labels[1] = labels[1], labels[0]
    b = coefficient(perms, labels)
    assert any(b)
    print("Control: exchanging row labels 0 and 1 gives a nonzero polynomial, P(1) =", sum(b))


def cycle(d):
    """Signed edge dictionary for Theorem 3 and its maximum label."""
    edges = {(0, 0): 1, (0, 1): -1, (1, 0): -1, (1, 1): 1}
    width = 1
    for k in range(2, d+1):
        pos, neg = ([j for j in range(s, k+2, 2) for _ in range(comb(k+1, j))]
                    for s in (1, 2))
        assert len(pos) == len(neg)+1
        steps = [t for pair in zip(pos, neg) for t in pair] + pos[-1:]
        new = {}
        start = 0
        for i, scale in enumerate(steps):
            for (u, v), eps in edges.items():
                e = start+u*scale, start+v*scale
                if e in new:
                    assert e == (start, start) and new.pop(e) == -eps*(-1)**i
                else:
                    new[e] = eps*(-1)**i
            start += width*scale
        edges, width = new, start
    return edges, width


def check_cycle(d):
    edges, width = cycle(d)
    plus = {i: j for (i, j), s in edges.items() if s == 1}
    minus_inv = {j: i for (i, j), s in edges.items() if s == -1}
    n = 1 + prod(2**(k+1)-1 for k in range(2, d+1))
    assert n % 2 == 0 and len(plus) == len(minus_inv) == n and len(edges) == 2*n
    assert set(plus) == set(plus.values()) == set(minus_inv) == set(minus_inv.values())
    assert edges[0, 0] == edges[width, width] == 1
    assert width == prod((k+1)*2**k for k in range(2, d+1))
    visited, v = set(), 0
    while v not in visited:
        visited.add(v)
        v = minus_inv[plus[v]]
    assert v == 0 and len(visited) == n
    for p in range(d+1):
        for q in range(d-p+1):
            assert sum(s * i**p * j**q for (i, j), s in edges.items()) == 0
    print(f"Degree {d}: one even permutation cycle of length {n}, maximum label {width}, all moments zero.")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so assertions stay enabled.")
    if "--matrix" in sys.argv:
        print(*MATRIX, sep="\n")
    check_graph()
    check_determinant()
    for degree in range(1, 5):
        check_cycle(degree)
