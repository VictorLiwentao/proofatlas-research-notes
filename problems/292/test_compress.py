"""Checks against the character formula, and tests of the signed orbit map."""
from itertools import product
from collections import Counter
from fractions import Fraction
from math import factorial, prod
from compress import lift, patterns, project, selected
from verify import chi, g, partitions


def fast_character(shape, cycle):
    # Conjugating the partition tensors its character with the sign.
    if len(shape) <= shape[0]:
        return chi(shape, cycle)
    transpose = tuple(sum(x > j for x in shape) for j in range(shape[0]))
    return (-1)**(sum(shape)-len(cycle)) * chi(transpose, cycle)


def reference(a, b, c):
    total = Fraction()
    for cycle in partitions(sum(a)):
        z = prod(j**m * factorial(m) for j, m in Counter(cycle).items())
        total += Fraction(prod(fast_character(t, cycle) for t in (a, b, c)), z)
    return total


def main():
    for n in range(6):
        cases = accepted = kept = 0
        for a, b, c in product(partitions(n), repeat=3):
            bounds = tuple(sum(x > 1 for x in v) for v in (a, b))
            pats = list(patterns(a, b, c))
            assert len(set(pats)) == len(pats)
            for pat in pats:
                assert project(lift(pat, bounds), bounds) == (pat, 1)
            answer = selected(a, b, c)
            assert len(answer) == g(a, b, c), (a, b, c)
            if n:
                assert reference(a, b, c) == len(answer)
            cases += 1
            kept += len(pats)
            accepted += len(answer)
        print(f'n={n}: {cases} triples, {kept} surviving patterns, {accepted} selected')
    for n in (6, 7, 8, 9, 10):
        cases = 0
        bound = 3 if n <= 7 else 2
        shapes = [s for s in partitions(n) if sum(x for x in s if x > 1) <= bound]
        for a, b, c in product(shapes, shapes, partitions(n)):
            assert len(selected(a, b, c)) == reference(a, b, c), (a, b, c)
            cases += 1
        print(f'n={n}: {cases} triples with at most {bound} nonsingleton occurrences per compressed axis')
    for n in (8, 20, 100):
        a = (1,)*n
        assert selected(a, a, (n,)) == [((0, 0, 1),)*n]
        assert not selected(a, a, (n-1, 1))
        print(f'n={n}: {n}! boards reduced to one pattern, both third margins passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
