"""Finite cross-checks for the brace reduction and the translation parameter."""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod
from random import Random

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23)


def inversions_sign(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


def matchings(edges):
    n = len(edges)
    def extend(i, used, permutation, cost):
        if i == n:
            yield tuple(permutation), cost
            return
        for j, color in edges[i].items():
            if j not in used:
                yield from extend(i + 1, used | {j}, permutation + [j], cost + color)
    return extend(0, set(), [], 0)


def brace(edges, k):
    n = len(edges)
    layer_sizes = [n] + [2] * max(1, k)
    N = sum(layer_sizes)
    layers = []
    offset = 0
    for size in layer_sizes:
        layers.append(range(offset, offset + size))
        offset += size
    new = [dict(row) for row in edges] + [{j: 0} for j in range(n, N)]
    for i, layer in enumerate(layers):
        for row in layer:
            for col in layers[(i + 1) % len(layers)]:
                new[row][col] = 1
    return new


def check_reduction(edges, k):
    original = dict(matchings(edges))
    if not original:
        return
    extended = brace(edges, k)
    n, N = len(edges), len(extended)
    expected = {p + tuple(range(n, N)): cost for p, cost in original.items() if cost <= k}
    obtained = {p: cost for p, cost in matchings(extended) if cost <= k}
    assert expected == obtained
    neighbors = [sum(1 << j for j in row) for row in extended]
    for size in range(1, N - 1):
        for rows in combinations(neighbors, size):
            union = 0
            for row in rows:
                union |= row
            assert union.bit_count() >= size + 2


def exhaustive_fibers():
    n = 3
    by_mask = {}
    for p in permutations(range(n)):
        indices = [(n * i + j) for i, j in enumerate(p)]
        mask = sum(1 << edge for edge in indices)
        by_mask[mask] = (inversions_sign(p), prod(PRIMES[edge] for edge in indices))
    distinct = set()
    for labels in product((-1, 0, 1), repeat=n * n):
        missing = sum(1 << e for e, value in enumerate(labels) if value < 0)
        red = sum(1 << e for e, value in enumerate(labels) if value == 1)
        groups = defaultdict(set)
        for mask in by_mask:
            if not mask & missing:
                groups[(mask & red).bit_count()].add(mask)
        distinct.update(frozenset(g) for g in groups.values())

    for F in distinct:
        origin = next(iter(F))
        V = {origin ^ other for other in F if all(m ^ origin ^ other in F for m in F)}
        q = len(F) // len(V)
        def value(t):
            return sum(by_mask[m][0] * by_mask[m][1]**t for m in F)
        assert any(value(t) != 0 for t in range(1, q + 1))
        probe = min(s.bit_count() for s in range(1 << (n*n))
                    if sum((m & s) == s for m in F) % 2)
        assert len(F) >= 2**probe
        if len(F) == 2**probe:
            assert q == 1 and value(1) != 0
    return len(distinct)


if __name__ == '__main__':
    for labels in product((-1, 0, 1), repeat=4):
        edges = [{j: labels[2*i+j] for j in range(2) if labels[2*i+j] >= 0}
                 for i in range(2)]
        for k in range(3):
            check_reduction(edges, k)
    rng = Random(221)
    for _ in range(60):
        edges = [{j: rng.randrange(2) for j in range(3) if j == i or rng.randrange(2)}
                 for i in range(3)]
        for k in range(4):
            check_reduction(edges, k)
    print('Brace extension and bijection checks passed.')
    print('Distinct nonempty 3-by-3 target families checked:', exhaustive_fibers())
