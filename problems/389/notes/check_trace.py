"""Direct fixed-graph check of the component-type identity, independent of cycle indices."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def partitions(n, largest):
    if n == 0:
        yield ()
    for first in range(1, min(n, largest) + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def edge_orbits(cycle_type):
    perm = []
    for length in cycle_type:
        first = len(perm)
        perm.extend(list(range(first + 1, first + length)) + [first])
    unseen = set(combinations(range(len(perm)), 2))
    orbits = []
    while unseen:
        edge = next(iter(unseen))
        orbit = []
        while edge in unseen:
            unseen.remove(edge)
            orbit.append(edge)
            edge = tuple(sorted(perm[i] for i in edge))
        orbits.append(orbit)
    return orbits


def component_type(n, graph):
    classes = [{i} for i in range(n)]
    for a, b in graph:
        first = next(group for group in classes if a in group)
        second = next(group for group in classes if b in group)
        if first is not second:
            first.update(second)
            classes.remove(second)
    return tuple(sorted(map(len, classes), reverse=True))


for n in range(2, 8):
    totals = Counter()
    edge_threshold_trace = 0
    for shape in partitions(n, n):
        marked = sum(k for k in shape if k > 1 and n % k == 0)
        if not marked:
            continue
        centralizer = prod(k**r * factorial(r) for k, r in Counter(shape).items())
        weight = Fraction((-1)**(n-len(shape)) * marked, centralizer)
        orbits = edge_orbits(shape)
        for mask in range(1 << len(orbits)):
            graph = [e for j, orbit in enumerate(orbits) if mask & (1 << j) for e in orbit]
            value = weight * (-1)**mask.bit_count()
            totals[component_type(n, graph)] += value
            if len(graph) <= 2:
                edge_threshold_trace += value
    expected = {(1,)*n: (-1)**(n-1), (n,): (-1)**n}
    assert {k: v for k, v in totals.items() if v} == expected
    if n == 4:
        assert edge_threshold_trace == 0
    print(f"n={n}: verified every component-type coefficient")
