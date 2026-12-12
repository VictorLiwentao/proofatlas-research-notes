"""Single update per depth for the binary deletion channel, Python 3.10+.

Small-depth illustration using binary64 arithmetic. This is not interval
arithmetic. Time and memory grow exponentially in the last depth.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import comb, fsum, log2


def words(j):
    return (''.join(bits) for bits in product('01', repeat=j))


def embeddings(x):
    """Number of embeddings for each subsequence, including the empty one."""
    counts = {'': 1}
    for bit in x:
        for y, multiplicity in list(counts.items()):
            counts[y + bit] = counts.get(y + bit, 0) + multiplicity
    return counts


def entropy(probabilities):
    return -fsum(p * log2(p) for p in probabilities if p)


@dataclass
class Level:
    depth: int
    z: float  # log2 Z_j
    law: dict
    rate: float  # R_j
    lower: float
    upper: float


def levels(d, depth):
    if not 0 < d < 1 or depth < 1:
        raise ValueError('Require 0 < d < 1 and depth >= 1.')
    q = 1.0 - d
    prev = {'': 1.0}
    total = penalty = 0.0
    for j in range(1, depth + 1):
        scale = [q**m * d**(j-m) for m in range(j+1)]
        if min(scale) == 0:
            raise ArithmeticError('Mask probability underflow at this depth.')
        counts = {x: embeddings(x) for x in words(j)}
        B = defaultdict(float)
        for x, row in counts.items():
            for y, e in row.items():
                B[y] += prev[x[:-1]] * e
        weights = {}
        for x, row in counts.items():
            correction = fsum(e * scale[len(y)] * log2(e / B[y])
                              for y, e in row.items())
            weights[x] = prev[x[:-1]] * 2.0**correction
        Z = fsum(weights.values())
        z = log2(Z)
        total += z
        penalty += entropy(comb(j, m)*v for m, v in enumerate(scale))
        T = j*(j+1)//2
        yield Level(j, z, {x: w/Z for x, w in weights.items()},
                    total/T, (total-penalty)/T, (total+j)/(T+j))
        prev = weights


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d', type=float, help='deletion probability')
    parser.add_argument('--depth', type=int, default=8)
    args = parser.parse_args()
    print('Floating-point illustration only. Raw bounds in (1.4).')
    print('  N       log2 Z_N            R_N          lower          upper')
    for a in levels(args.d, args.depth):
        print(f'{a.depth:3d} {a.z:14.9f} {a.rate:14.9f}'
              f' {a.lower:14.9f} {a.upper:14.9f}')
