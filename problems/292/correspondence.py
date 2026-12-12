#!/usr/bin/env python3
"""Construct the triple correspondence of (1.1), including intermediate axes."""

from collections import Counter
from itertools import combinations_with_replacement, product

from verify import (
    cache,
    flags,
    g,
    insert,
    merge,
    order,
    partitions,
    primes,
    recolor,
    rowword,
    solve,
    ssyt,
    tableaux,
    tables,
    unpack,
    weight,
)


def axis_front(t, s):
    return tuple(sorted((v[s], *v[:s], *v[s + 1 :]) for v in t))


def axis_back(t, s):
    return tuple(sorted((*v[1 : s + 1], v[0], *v[s + 1 :]) for v in t))


def encode(t, s, d):
    """Restore the original coordinate order before comparing output boards."""
    result = Counter()
    for (eta, profile, (_, u)), m in recolor(axis_front(t, s), d).items():
        result[eta, profile, order(axis_back(u, s))] += m
    return result


@cache
def dictionary(margins, s, p):
    previous = tuple(range(s + 1, 3))
    moves = {}
    outputs = {}
    labels = {}
    for t in sorted(tables(*margins), key=order):
        source = {t: 1}
        if insert(moves, flags(t, previous), p, source) is not None:
            continue
        choices = {}
        for u, m in source.items():
            merge(choices, m, encode(u, s, len(margins[s])), p)
        key = insert(outputs, choices, p)
        assert key is not None
        P, H = unpack(key)
        assert ssyt(P) and weight(rowword(P), len(margins[s])) == margins[s]
        labels[t] = (P, H)
    return labels


def record(t, dims, p):
    out = [None] * 3
    for axis in [2, 1, 0]:
        margins = tuple(weight(w, d) for w, d in zip(zip(*t), dims))
        P, t = dictionary(margins, axis, p)[t]
        out[axis] = P
    return tuple(out) + (t,)


def test(n, dims, p):
    alphabet = list(product(*(range(1, d + 1) for d in dims)))
    source = list(combinations_with_replacement(alphabet, n))
    actual = {record(t, dims, p) for t in source}
    assert len(source) == len(actual)
    expected = set()
    shapes = [[a for a in partitions(n) if len(a) <= d] for d in dims]
    for a, b, c in product(*shapes):
        winners = solve(a, b, c, p)[0]
        assert len(winners) == g(a, b, c)
        expected.update(
            product(
                tableaux(a, dims[0]),
                tableaux(b, dims[1]),
                tableaux(c, dims[2]),
                winners,
            )
        )
    assert actual == expected
    dictionary.cache_clear()
    print(
        f"triple map n={n}, alphabets={dims}, p={p}, all {len(source)} inputs and outputs agree",
        flush=True,
    )


if __name__ == "__main__":
    for n in range(1, 6):
        for p in primes(n):
            test(n, (2, 2, 2), p)
    for n in (2, 3, 4):
        test(n, (3, 2, 2), primes(n)[0])
