"""Reference arithmetic for An effective series for the sharp Lieb--Oxford constant.

No third-party dependencies. Real levels are of theoretical size. Use check.py
for a small exhaustive example and tests with sparse arrays at the true scales.
Cell labels are 1..ell**3 in lexicographic order. 0 denotes the empty slot.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from itertools import combinations, combinations_with_replacement


def ceil_cuberoot(m):
    """Least integer r with r**3 >= m."""
    if m < 0:
        raise ValueError("nonnegative integer required")
    a, b = -1, 1 << ((m.bit_length()+2)//3)
    while b-a > 1:
        c = (a+b)//2
        if c**3 < m:
            a = c
        else:
            b = c
    return b


@dataclass(frozen=True)
class Grid:
    ell: int
    h: F
    s: F
    K: int
    Q: int
    p: int

    @property
    def d(self):
        return self.ell**3

    def coords(self, label):
        if not (1 <= label <= self.d):
            raise ValueError("not a cell")
        i, yz = divmod(label-1, self.ell**2)
        j, k = divmod(yz, self.ell)
        return i, j, k

    def ab(self, i, j):
        r = self.h * isqrt(sum((x-y)**2 for x,y in zip(self.coords(i), self.coords(j))))
        return 1/(r+3*self.h+2*self.s), 1/max(self.s/2, r-2*self.h)


def level(n):
    if n < 1:
        raise ValueError("n must be positive")
    t = 2**n
    ell, K = 32*t**18, 3*t**3
    d = ell**3
    Q = K*(d+1)*t**6
    # d.bit_length() = ceil(log2(d+1)) for every positive integer d
    return Grid(ell, F(1,32*t**11), F(1,t*t), K, Q, 16*t*K*Q*d.bit_length())


def evaluate(g, rows):
    """Return G, Hhat, S. rows is a sequence of (multiplicity, occupied slots).
    Empty slots may be omitted. Missing rows are empty. Repeats are allowed.
    """
    counts, used, pair = Counter(), 0, F(0)
    for freq, row in rows:
        row = tuple(i for i in row if i != 0)
        if len(row) > g.K or not isinstance(freq, int) or freq < 0:
            raise ValueError("bad row")
        if freq == 0:
            continue
        used += freq
        for i in row:
            counts[i] += freq
        pair += freq * sum((g.ab(i,j)[1] for i,j in combinations(row,2)), F(0))
    if used > g.Q:
        raise ValueError("too many rows")
    if not counts:
        return F(0), F(0), F(0)
    direct = F(0)
    for i,j in combinations_with_replacement(counts, 2):
        direct += (1 if i==j else 2)*counts[i]*counts[j]*g.ab(i,j)[0]
    G = direct/(2*g.Q**2) - pair/g.Q
    Hhat = sum(c*ceil_cuberoot(g.Q**2*c) for c in counts.values()) / (g.h*g.Q**2)
    return G, Hhat, max(G,F(0))/Hhat


def enumerate_rows(g):
    """Finite mathematical reference. Full enumeration is infeasible at n=1.
    Use a base-(d+1) counter, avoiding construction of the alphabet as a list.
    """
    base = g.d+1
    for index in range(base**(g.Q*g.K)):
        rows = []
        for a in range(g.Q):
            row = []
            for slot in range(g.K):
                index, i = divmod(index, base)
                if i:
                    row.append(i)
            if row:
                rows.append((1,tuple(reversed(row))))
        yield list(reversed(rows))


def moments(g):
    """Compute b and Smax for a small user-supplied grid."""
    hi, lo, best = F(0), F(0), F(0)
    for rows in enumerate_rows(g):
        score = evaluate(g,rows)[2]
        power = score**g.p
        hi += score*power
        lo += power
        best = max(best,score)
    return hi/lo, best


def witness(g, b):
    """First array of score > b and the radius of its auxiliary ball."""
    for rows in enumerate_rows(g):
        _, Hhat, score = evaluate(g, rows)
        if score > b:
            bound = (2+b)*g.K**2 / ((score-b)*Hhat)
            return rows, 1 - (-bound.numerator // bound.denominator)
    raise ValueError("no strict witness")


if __name__ == "__main__":
    for n in (1,2,5,10):
        g = level(n)
        print(f"n={n}: K={g.K}, side in cells={g.ell}, slots={g.Q*g.K}")
