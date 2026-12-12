#!/usr/bin/env python3
"""Check both complete tableau outputs, and commutation including missing edges."""

from collections import Counter
from itertools import groupby, product

from verify import (
    ballot,
    bottom,
    cache,
    g,
    partitions,
    primes,
    replace,
    rowword,
    solve,
    ssyt,
    tableaux,
    trim,
    weight,
)


def bottom_edge(t, r, up):
    st = []
    rights = []
    for a, (i, j, k) in sorted(
        enumerate(t), key=lambda u: (u[1][0], -u[1][2], u[1][1])
    ):
        if j == r + 1:
            st.append(a)
        elif j == r:
            if st:
                st.pop()
            else:
                rights.append(a)
    if up:
        return replace(t, st[0], 1, r) if st else None
    return replace(t, rights[-1], 1, r + 1) if rights else None


def highest(t, h):
    while True:
        for r in range(1, h):
            u = bottom_edge(t, r, True)
            if u is not None:
                t = u
                break
        else:
            return t


def row_insert(word):
    rows = []
    for x in word:
        for row in rows:
            q = next((j for j, u in enumerate(row) if u > x), None)
            if q is None:
                row.append(x)
                break
            row[q], x = x, row[q]
        else:
            rows.append([x])
    return tuple(map(tuple, rows))


def atom(S):
    return tuple(sorted((1, j, k) for k, row in enumerate(S, 1) for j in row))


def ss_edge(P, r, up):
    a = bottom_edge(atom(P), r, up)
    if a is not None:
        return tuple(
            tuple(j for i, j, k in row)
            for _, row in groupby(sorted(a, key=lambda t: t[2]), lambda t: t[2])
        )


def generate(lam, h):
    for T in tableaux(lam, h * h):
        yield tuple(
            sorted(
                (1 + (q - 1) // h, 1 + (q - 1) % h, k)
                for k, row in enumerate(T, 1)
                for q in row
            )
        )


@cache
def base(a, b, c, p):
    return solve(a, b, c, p, True)[1]


def image(t, c, p, h=3):
    u = highest(t, h)
    assert ballot(bottom(u))
    a = weight(tuple(i for i, j, k in u), h)
    b = trim(weight(bottom(u), h))
    P, H = base(a, b, c, p)[u]
    Q = row_insert(bottom(t))
    assert tuple(map(len, Q)) == b
    assert ssyt(P) and ssyt(Q)
    assert sorted(rowword(P)) == sorted(i for i, j, k in t)
    assert sorted(rowword(Q)) == sorted(j for i, j, k in t)
    return P, Q, H


def all_checks():
    h = 3
    for n in range(1, 6):
        count = pairs = moves = squares = 0
        for c in partitions(n):
            if len(c) > h:
                continue
            for p in primes(n):
                f = {t: image(t, c, p, h) for t in generate(c, h)}
                inv = {w: t for t, w in f.items()}
                assert len(inv) == len(f)
                occ = Counter((P, Q) for P, Q, _ in f.values())
                for a, b in product(partitions(n), repeat=2):
                    if max(len(a), len(b)) > h:
                        continue
                    val = g(a, b, c)
                    for P, Q in product(tableaux(a, h), tableaux(b, h)):
                        assert occ[P, Q] == val
                        pairs += 1
                edges = list(product(range(1, h), (True, False)))
                for t, (P, Q, H) in f.items():
                    count += 1
                    for r, d in edges:
                        u = bottom_edge(t, r, d)
                        V = ss_edge(Q, r, d)
                        assert (u is None) == (V is None)
                        if u is not None:
                            assert f[u] == (P, V, H)
                        moves += 1
                        for s, e in edges:
                            W = ss_edge(P, s, e)
                            v = inv[W, Q, H] if W else None
                            left = bottom_edge(v, r, d) if v else None
                            right = inv[W, V, H] if W and V else None
                            assert left == right
                            squares += 1
                base.cache_clear()
        print(
            "full map n=%d, inputs=%d, pairs including zero=%d, bottom arrows=%d, squares=%d"
            % (n, count, pairs, moves, squares),
            flush=True,
        )


if __name__ == "__main__":
    all_checks()
