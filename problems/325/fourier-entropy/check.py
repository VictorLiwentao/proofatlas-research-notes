"""Exact enumeration of the prefix flow and numerical entropy checks."""
from fractions import Fraction
from itertools import product
from math import comb, e, log, log2
import numpy as np


def walsh(row):
    a = np.array(row, dtype=np.int64)
    step = 1
    while step < len(a):
        pairs = a.reshape(-1, 2, step)
        p, q = pairs[:, 0].copy(), pairs[:, 1].copy()
        pairs[:, 0] = p + q
        pairs[:, 1] = p - q
        step *= 2
    return a


def check(truth):
    n = len(truth).bit_length() - 1
    mass = [Fraction(int(z)**2, len(truth)**2) for z in walsh(truth)]
    size = [s.bit_count() for s in range(len(truth))]
    flow = [sum((mass[s] / comb(size[s], size[a]) for s in range(len(truth))
                 if s & a == a), Fraction(0)) for a in range(len(truth))]
    entropy = sum(p*log2(1/p) for p in mass if p)
    influence = sum(k*p for k, p in zip(size, mass))
    net = 0
    for a, p in enumerate(mass):
        children = [a | 1 << i for i in range(n) if not a & (1 << i)]
        assert flow[a] == p + sum(flow[s] for s in children)/(size[a]+1)
        if p:
            net += p*log2(flow[a]/p)
        for s in children:
            if flow[s]:
                net += flow[s]*log2(flow[a]/flow[s])/(size[a]+1)
    assert abs(entropy-net) < 1e-10
    first = [mass[0]] + [flow[1 << i] for i in range(n)]
    assert sum(first) == 1
    assert sum(p*log2(1/p) for p in first if p) <= (3+1/e)*influence/log(2)+1e-12


if __name__ == '__main__':
    for truth in product([1,-1], repeat=8):
        check(truth)
    print('All 256 three-variable sign tables passed exact flow and numerical entropy checks.')
    for k in range(6, 17):
        n, d = 4**k, 8*k
        h = (comb(n,d).bit_length()-1)//2
        assert 4**h <= comb(n, d) < 4**(h+1)
        assert h+k < n-1 and h+1 <= n//2
        assert 16*n <= 2**h
        assert d-(2+2*k) >= log(2*n)
        assert (n-2-2*k)/2 >= log(2*n)
    print('Verified the candidate parameter inequalities at k=6 through 16.')
