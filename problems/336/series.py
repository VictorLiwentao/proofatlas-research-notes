"""Rational coefficient computation for the square-lattice threshold series.

Python 3.10 or later. The bound is on the number of tested sites,
i.e. volume plus external vertex boundary, including the origin.
"""
from collections import Counter
from fractions import Fraction
from math import comb
import argparse


def neighbours(diagonal):
    return tuple((x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)
                 if 0 < abs(x) + abs(y) <= 1 + diagonal)


def animals(degree, diagonal):
    """Rooted sets, without quotienting by rotations or lattice translations."""
    offsets = neighbours(diagonal)
    counts = Counter()

    def visit(seen, todo, occupied):
        # seen consists of the tested sites AND the sites in the queue.
        # Every site in the queue will have to be tested.
        if len(seen) > degree:
            return
        if not todo:
            counts[occupied, len(seen)-occupied] += 1
            return
        (x, y), *rest = todo
        visit(seen, rest, occupied)  # vacant
        fresh = [(x+i, y+j) for i, j in offsets if (x+i, y+j) not in seen]
        if len(seen) + len(fresh) <= degree:
            visit(seen.union(fresh), rest + fresh, occupied+1)  # occupied

    visit({(0, 0)}, [(0, 0)], 0)
    return counts


def product(a, b, degree):
    c = Counter()
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            if i + j + k + l <= degree:
                c[i+k, j+l] += u*v
    return c


def quadratic_sum(a, b, i, j):
    """The convolution at x^i y^j excluding both constant-term factors."""
    return sum(a[r, s]*b[i-r, j-s] for r in range(i+1) for s in range(j+1)
               if 0 < r+s < i+j)


def root(h, degree):
    """sqrt(1-h), after the variables have been scaled by 4."""
    out = Counter({(0, 0): 1})
    for n in range(1, degree+1):
        for i in range(n+1):
            j = n-i
            twice = -h[i, j] - quadratic_sum(out, out, i, j)
            if twice % 2:
                raise ArithmeticError('unexpected odd numerator')
            out[i, j] = twice//2
    return out


def coefficients(a, b, degree):
    """Return 4^(i+j) times the coefficient in the difference of roots / denominator."""
    f = Counter({(i, j): v * 4**(i+j) for (i, j), v in a.items() if i+j <= degree})
    g = Counter({(j, i): v * 4**(i+j) for (i, j), v in b.items() if i+j <= degree})
    r, s = root(f, degree), root(g, degree)
    d = root(product(f, g, degree), degree)
    out = Counter()
    for n in range(1, degree+1):
        for i in range(n+1):
            j = n-i
            out[i, j] = s[i, j] - r[i, j] - quadratic_sum(d, out, i, j)
    return out


def prefixes(c, degree):
    v = Fraction(1, 2)
    for n in range(1, degree+1):
        term = sum(Fraction(c[i, n-i], 2 * 4**n * (n+1) * comb(n, i))
                   for i in range(n+1))
        v += term
        yield n, term, v


def overlap(a, b):
    """Exact integral of (1-f)(1-g), where f, g use the supplied finite tables."""
    u = Counter({(0, 0): 1})
    v = Counter({(0, 0): 1})
    for (i, j), count in a.items():
        u[i, j] -= count
    for (i, j), count in b.items():
        v[j, i] -= count
    return sum(Fraction(x*y, (i+j+k+l+1) * comb(i+j+k+l, i+k))
               for (i, j), x in u.items() for (k, l), y in v.items())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', type=int, default=20)
    args = parser.parse_args()
    if args.degree < 1:
        parser.error('degree must be positive')
    A, B = (animals(args.degree, diagonal) for diagonal in (False, True))
    print('D  four_count  eight_count  increment  exact_prefix')
    for n, term, value in prefixes(coefficients(A, B, args.degree), args.degree):
        counts = [sum(t[i, n-i] for i in range(n+1)) for t in (A, B)]
        print(n, *counts, term, value)
    print('overlap integral', overlap(A, B))
    print('These are partial sums, not certified decimal estimates.')
