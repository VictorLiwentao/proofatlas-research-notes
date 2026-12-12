#!/usr/bin/env python3
"""Literal enumeration of allowed piles, including no-certificates, for tiny cases."""

from itertools import product

from verify import flags, g, order, partitions, primes, solve, tables, trim, weight


def divisible(deck, p):
    return all(m % p == 0 for m in deck.values())


def direct(a, b, c, p):
    out = []
    T = sorted(tables(a, b, c), key=order)
    for i, t in enumerate(T):
        decks = [flags(s, (0, 1, 2)) for s in T[: i + 1]]
        found = None
        for copies in product(range(p), repeat=i):
            D = decks[i].copy()
            for q, deck in zip(copies, decks):
                for key, v in deck.items():
                    D[key] += q * v
            if divisible(D, p):
                found = copies + (1,)
                break
        if found:
            out.append(t)
        # Dual: find a pile of distinct label types with up to p-1 copies,
        # covering all previous columns in packets and t with one extra.
        labels = sorted({z for deck in decks for z in deck})
        if len(labels) <= 7 and p <= 5:
            dual = any(
                all(
                    sum(d[z] * k for z, k in zip(labels, q)) % p == int(j == i)
                    for j, d in enumerate(decks)
                )
                for q in product(range(p), repeat=len(labels))
            )
            assert dual != bool(found)
        if a == b == c == (2, 1):
            print("".join("".join(map(str, s)) + " " for s in t), found)
    return out


def closure():
    p = 7
    small = []
    pairs = 0
    C = {}
    for n in (1, 2, 3):
        for triple in product(partitions(n), repeat=3):
            for t in solve(*triple, p)[0]:
                small.append(t)
    for t, u in product(small, repeat=2):
        v = tuple(sorted(t + u))
        key = tuple(trim(weight(q, len(v))) for q in zip(*v))
        if key not in C:
            C[key] = set(solve(*key, p)[0])
        assert v in C[key]
        pairs += 1
    print("Ordered pairs checked for addition, p=7:", pairs)


if __name__ == "__main__":
    num = 0
    for n in (1, 2, 3):
        for a, b, c in product(partitions(n), repeat=3):
            if len(tables(a, b, c)) > 6:
                continue
            p = primes(n)[0]
            result = direct(a, b, c, p)
            assert result == solve(a, b, c, p)[0] and len(result) == g(a, b, c)
            num += 1
    print("Tiny instances checked by direct enumeration:", num)
    closure()
