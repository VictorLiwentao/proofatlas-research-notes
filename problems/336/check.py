"""Independent finite checks of cluster counts, coefficients and integrals."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial

import series
import brackets


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def grow(limit, diagonal):
    # Grow all distinct occupied sets. The cost |A union boundary(A)|
    # is monotone under inclusion, so no pruned set has a wanted child.
    counts = Counter({(0, 1): 1})
    layer = {frozenset([(0, 0)])}
    directions = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)
                  if (x or y) and (diagonal or not x*y)]
    while layer:
        children = set()
        for shape in layer:
            boundary = {(x+dx, y+dy) for x, y in shape for dx, dy in directions} - shape
            if len(shape) + len(boundary) > limit:
                continue
            counts[len(shape), len(boundary)] += 1
            children.update(shape.union((site,)) for site in boundary)
        layer = children
    return counts


def mul(a, b, bound):
    result = Counter()
    for (x, y), v in a.items():
        for (i, j), w in b.items():
            if x+y+i+j <= bound:
                result[x+i, y+j] += v*w
    return result


def power_list(a, n):
    tab = [Counter({(0, 0): 1})]
    for _ in range(n):
        tab.append(mul(tab[-1], a, n))
    return tab


def beta(i, j):
    return Q(factorial(i)*factorial(j), factorial(1+i+j))


def independent_terms(a, b, n):
    # Use signed binomial expansion over ordered lists instead of square roots.
    x = power_list(a, n)
    y = power_list(Counter({(j, i): w for (i, j), w in b.items()}), n)
    ans = Counter()
    for k in range(n//2+1):
        bk = Q(comb(2*k, k), 4**k)
        for m in range(1, n-2*k+1):
            am = Q(comb(2*m, m), 4**m*(2*m-1))
            for sign, (c, d) in [(1, (k+m, k)), (-1, (k, k+m))]:
                for key, v in mul(x[c], y[d], n).items():
                    ans[key] += sign * bk * am * v
    return ans


def one_curve(a, b, n):
    c = series.coefficients(a, b, n)
    z = independent_terms(a, b, n)
    terms = list(series.prefixes(c, n))
    for degree, term, _ in terms:
        for i in range(degree+1):
            j = degree-i
            check(c[i, j] == z[i, j]*4**degree, (i, j, 'formal roots'))
        expected = sum(z[i, degree-i]*beta(i, degree-i) for i in range(degree+1))/2
        check(expected == term, (degree, 'beta weights'))
    return terms


def integral(a):
    return sum(v*beta(i, j) for (i, j), v in a.items())


def rectangle(n, kmax, a, b):
    # Evaluate the independent finite check of the error bound in Section 5.
    # No degree truncation on products after the two individual cutoffs.
    bound = (3*kmax-2)*n
    u = Counter({(j, i):v for (i, j),v in b.items()})
    h = mul(a, u, bound)
    d = Counter()
    e = Counter()
    x = y = t = Counter({(0, 0): 1})
    for i in range(kmax):
        for ij, v in t.items():
            e[ij] += Q(comb(2*i, i), 4**i)*v
        t = mul(t, h, bound)
        x, y = mul(x, a, bound), mul(y, u, bound)
        m = i+1
        am = Q(comb(2*m, m), 4**m*(2*m-1))
        for key, v in x.items():
            d[key] += am*v
        for key, v in y.items():
            d[key] -= am*v
    return (1+integral(mul(d, e, bound)))/2


def verify_grid(a, b, limit):
    # Direct rational evaluations of f and g, without integer scaling.
    # Enumerate each lattice at its own occupation density.
    m = brackets.grid_size(limit)
    check(m//2 < limit**2 <= m and m & (m-1) == 0, 'grid size')
    x, y, lo, hi = brackets.bracket(a, b, limit)
    for table, point, bound in ((a, x, lo), (b, y, 1-hi)):
        def odds_ratio(r):
            prob = sum(count*r**i*(1-r)**j for (i, j), count in table.items()
                       if i+j <= limit)
            return 1-(1-r)/prob
        check(odds_ratio(point) == bound, 'grid maximizer')
        check(bound == max(odds_ratio(Q(i, m)) for i in range(m)), 'grid bound')
    check(Q(brackets.outward(lo, False)) <= lo <= hi <= Q(brackets.outward(hi, True)),
          'outward rounding')


def tree_test():
    # Full binary tree, with independent OR and AND pairs of sites.
    # Whether the root cluster is finite is known exactly in this test.
    for i in range(1, 100):
        p = Q(i, 100)
        x = 1-(1-p)**2
        y = (1-p)**2
        def extinction(t):
            return min(Q(1), (1-t)/t)
        a, b = extinction(x), extinction(y)
        check(a == 1-x+x*a*a and b == 1-y+y*b*b, 'tree extinction')
        check((1-a)*(1-b) == 0 and a*b < 1, 'matching')
        check((1-b)/(1-a*b) == int(2*(1-p)**2 > 1), 'phase indicator')
    print('Known tree pair with threshold 1-1/sqrt(2): 99 exact phase tests OK')


def square_crossing_tests():
    # Exhaustive boundary convention test for small site rectangles.
    for w, h in [(3, 3), (4, 3), (3, 4)]:
        box = {(i, j) for i in range(w) for j in range(h)}
        def connects(sites, direction, last, diagonal):
            seen = {s for s in sites if s[direction] == 0}
            pending = list(seen)
            while pending:
                x, y = pending.pop()
                if (x, y)[direction] == last:
                    return True
                for dx, dy in series.neighbours(diagonal):
                    v = (x+dx, y+dy)
                    if v in sites and v not in seen:
                        seen.add(v)
                        pending.append(v)
            return False
        for s in range(w*h+1):
            for chosen in combinations(box, s):
                a = set(chosen)
                check(connects(a, 0, w-1, False) != connects(box-a, 1, h-1, True),
                      (w, h, a))
    print('Four/eight-neighbour crossing alternative: all 8704 configurations OK')


def main():
    a, b = [series.animals(20, diag) for diag in (False, True)]
    for diag, table in enumerate((a, b)):
        check(grow(20, bool(diag)) == table, 'growth vs exploration')
        print(f'{4+4*diag} neighbours: {sum(table.values())} rooted sets including'
              ' the empty outcome through degree 20, both counts agree')
    p = one_curve(a, b, 20)
    rev = one_curve(b, a, 20)
    check(all(v[2]+w[2] == 1 for v, w in zip(p, rev)), 'swap symmetry')
    check([v[1] for v in p[:9]] == [0, 0, 0, 0, Q(1, 120), Q(1, 336),
          Q(73, 26880), Q(289, 53760), -Q(13, 46080)], 'first terms')
    print('Formal roots vs binomial lists, exact beta integrals, swap symmetry through degree 20 OK')
    print('Prefix at degree 20:', p[-1][2])
    u = Counter({(j, i):v for (i, j), v in b.items()})
    check(series.overlap(a, b) == 1-integral(a)-integral(u)+integral(mul(a, u, 40)),
          'overlap')
    print('Overlap at degree 20:', series.overlap(a, b))
    a8, b8 = [series.animals(8, diag) for diag in (False, True)]
    value = rectangle(8, 4, a8, b8)
    check(value + rectangle(8, 4, b8, a8) == 1, 'rectangular sum')
    print('Rectangular approximation at L=8, K=4:', value)
    for limit in (1, 5, 9, 16, 20):
        verify_grid(a, b, limit)
    print('Direct rational grid bounds vs scaled integer maxima at L=1,5,9,16,20 OK')
    tree_test()
    square_crossing_tests()
    print('All finite checks passed. No floating point was used.')


if __name__ == '__main__':
    main()
