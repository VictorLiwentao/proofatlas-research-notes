"""Certified lower and upper bounds from the paired finite tables in Section 5."""
import argparse
from fractions import Fraction

import series


def grid_size(limit):
    """Smallest power of two at least limit squared. Grids are nested."""
    return 1 << (limit**2 - 1).bit_length()


def maximum(table, limit):
    """Grid maximizer of the nonempty sum, returning its density and odds."""
    m = grid_size(limit)
    terms = [(i, j-1, c*m**(limit-i-j)) for (i, j), c in table.items()
             if i and i+j <= limit and c]
    denominator = m**(limit-1)
    best, at = 0, 0
    for r in range(1, m):
        value = sum(w*r**i*(m-r)**k for i, k, w in terms)
        if value > best:
            best, at = value, r
    return Fraction(at, m), Fraction(best, denominator)


def bracket(a, b, limit):
    x, left = maximum(a, limit)
    y, right = maximum(b, limit)
    if left*right > 1:
        raise ArithmeticError('paired animal inequality failed')
    return x, y, left/(1+left), 1/(1+right)


def outward(value, upper, digits=6):
    """Print a decimal rounded towards the exterior of the interval."""
    units = 10**digits
    a, b = value.numerator*units, value.denominator
    z = (a + (b-1 if upper else 0))//b
    return f'{z//units}.{z%units:0{digits}d}'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', type=int, default=20)
    args = parser.parse_args()
    if args.degree < 1:
        parser.error('degree must be positive')
    tables = [series.animals(args.degree, diagonal) for diagonal in (False, True)]
    print('L grid maximizer_4 maximizer_8 lower_down upper_up')
    lo, hi = Fraction(0), Fraction(1)
    for n in range(1, args.degree+1):
        x, y, new_lo, new_hi = bracket(*tables, n)
        if not (lo <= new_lo <= new_hi <= hi):
            raise ArithmeticError('non-nested bounds')
        lo, hi = new_lo, new_hi
        print(n, grid_size(n), x, y, outward(lo, False), outward(hi, True))
    print('Final lower bound:', lo)
    print('Final upper bound:', hi)
