#!/usr/bin/env python3
"""Show exactly which boards contribute, with optional grouping witnesses."""

import argparse
from collections import Counter

from verify import bitableau, flags, insert, order, primes, tables


def shape(s):
    c = tuple(map(int, s.split(",")))
    if not c or min(c) < 1 or c != tuple(sorted(c, reverse=True)):
        raise argparse.ArgumentTypeError("Use a partition such as 3,2,1.")
    return c


def show(t):
    return " ".join(
        "".join(map(str, x)) if all(v < 10 for v in x) else str(x) for x in t
    )


def winning(margins, p):
    placed = {}
    for t in sorted(tables(*margins), key=order):
        pile = {t: 1}
        if insert(placed, flags(t, (0, 1, 2)), p, pile) is not None:
            continue
        assert pile[t] == 1 and max(pile, key=order) == t
        marks = Counter()
        for u, r in pile.items():
            for label, m in flags(u, (0, 1, 2)).items():
                marks[label] += r * m
        assert all(q % p == 0 for q in marks.values())
        yield t, pile, sum(marks.values()) // p


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mu", type=shape)
    parser.add_argument("nu", type=shape)
    parser.add_argument("lam", type=shape)
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    margins = (args.mu, args.nu, args.lam)
    n = sum(args.mu)
    if any(sum(c) != n for c in margins):
        parser.error("Partitions must have equal sizes.")
    p = primes(n)[0]
    print("Margins", margins, "prime", p)
    count = 0
    for t, pile, npacks in winning(margins, p):
        count += 1
        print("Board", count, show(t))
        print("  rows", bitableau(t))
        print(
            "  certificate uses",
            len(pile),
            "distinct boards,",
            sum(pile.values()),
            "copies and",
            npacks,
            "packets",
        )
        if args.witness:
            for u in sorted(pile, key=order):
                print("   ", pile[u], "x", show(u))
    print("Kronecker coefficient", count)
