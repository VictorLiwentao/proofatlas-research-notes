"""Exhaustively classify parity-homogeneous cubes of distinct edges on 4 and 5 vertices."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def pairings(edges):
    if not edges:
        yield ()
        return
    e, *rest = edges
    for j, f in enumerate(rest):
        for tail in pairings(rest[:j] + rest[j+1:]):
            yield ((e, f),) + tail


def check(n, m):
    edges = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(edges)}
    actions = [[index[tuple(sorted((p[a], p[b])))] for a, b in edges]
               for p in permutations(range(n))]
    @lru_cache(None)
    def canonical(mask):
        active = [i for i in range(len(edges)) if mask >> i & 1]
        return min(sum(1 << action[i] for i in active) for action in actions)

    tally = Counter()
    for union in combinations(range(len(edges)), 2*m):
        for pairs in pairings(union):
            tally['all'] += 1
            types = {}
            for bits in product((0, 1), repeat=m):
                cls = canonical(sum(1 << pair[b] for pair, b in zip(pairs, bits)))
                parity = sum(bits) % 2
                if types.setdefault(parity, cls) != cls:
                    break
            else:
                tally['one type' if types[0] == types[1] else 'two types'] += 1
    print(n, m, dict(tally))
    if m >= 4:
        assert tally['two types'] == 0
    if n == 4 and m == 3:
        assert tally['two types'] > 0


if __name__ == '__main__':
    for n, m in [(4, 3), (5, 3), (5, 4), (5, 5)]:
        check(n, m)
