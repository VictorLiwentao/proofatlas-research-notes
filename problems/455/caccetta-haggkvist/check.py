"""Exact finite checks for the layered Caccetta–Häggkvist constructions."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product


def layered_graph(g, layers):
    graph = []
    for layer in range(layers):
        following = (layer + 1) % layers
        for index in range(g):
            successor = layer * g + (index + 1) % g
            graph.append([successor, *range(following * g, (following + 1) * g)])
    return graph


def directed_girth(graph):
    best = len(graph) + 1
    for start in range(len(graph)):
        distances = {start: 0}
        todo = deque([start])
        while todo:
            current = todo.popleft()
            next_distance = distances[current] + 1
            if next_distance >= best:
                continue
            for head in graph[current]:
                if head == start:
                    best = next_distance
                elif head not in distances:
                    distances[head] = next_distance
                    todo.append(head)
    return best


def tight_certificate(g):
    allowed = [g] + [g - 1] * (g - 1)
    corrections = [Fraction(0)] * g
    corrections[-1] = Fraction(1, 3 * g * g)
    for i in range(g - 1, 0, -1):
        corrections[i - 1] = -corrections[i] / (g - 1)
    weights = []
    for count, correction in zip(allowed, corrections):
        mass = Fraction(g - 1, g) + correction
        weights += [mass / count] * count + [Fraction(0)] * (g - count)
    return weights


def check_packing(graph, weights):
    assert len(graph) == len(weights)
    assert min(weights) >= 0
    incoming = [Fraction(0)] * len(graph)
    for weight, heads in zip(weights, graph):
        for head in heads:
            incoming[head] += weight
    assert max(incoming) <= 1


def check_family(g):
    graph = layered_graph(g, layers=g)
    assert min(map(len, graph)) == g + 1
    assert all(len(set(heads)) == g + 1 for heads in graph)
    assert directed_girth(graph) == g
    assert len(graph) == (g - 1) * (g + 1) + 1
    weights = tight_certificate(g)
    check_packing(graph, weights)
    assert sum(weights) > g - 1
    assert sum(w > 0 for w in weights) == g * g - g + 1

    graph = layered_graph(g, layers=g + 1)
    assert directed_girth(graph) == g
    ball = set(range(g))
    for radius in range(g):
        assert ball == set(range((radius + 1) * g))
        if radius == g - 2:
            assert len(ball) // g == g - 1
        if radius == g - 1:
            weights = [Fraction(int(v in ball), g + 1) for v in range(len(graph))]
            check_packing(graph, weights)
            assert sum(weights) > g - 1
        ball |= {head for v in ball for head in graph[v]}


def solve_square(rows, rhs):
    """Return the unique rational solution, or None for a singular matrix."""
    size = len(rhs)
    aug = [[Fraction(x) for x in (*row, value)] for row, value in zip(rows, rhs)]
    for col in range(size):
        pivot = next((r for r in range(col, size) if aug[r][col]), None)
        if pivot is None:
            return None
        aug[pivot], aug[col] = aug[col], aug[pivot]
        scale = aug[col][col]
        aug[col] = [x / scale for x in aug[col]]
        for r in range(size):
            if r != col:
                factor = aug[r][col]
                aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col])]
    return tuple(row[-1] for row in aug)


def check_support_by_enumeration():
    """Independently maximize on every possible layer support-size pattern, g=3."""
    g = 3
    smallest = g * g
    for counts in product(range(g + 1), repeat=g):
        # A pattern admits totals s iff s_i >= 0 and s_i + k_i*s_(i-1) <= k_i.
        # Uniform redistribution across allowed vertices realizes these conditions.
        rows, bounds = [], []
        for i, count in enumerate(counts):
            row = [0] * g
            row[i], row[(i - 1) % g] = 1, count
            rows.append(row)
            bounds.append(count)
            negative = [0] * g
            negative[i] = -1
            rows.append(negative)
            bounds.append(0)
        # Need s_i <= 1 even if every coordinate in the following layer is zero.
        # Its heads still receive the whole preceding layer mass.
        for i in range(g):
            row = [0] * g
            row[i] = 1
            rows.append(row)
            bounds.append(1)
        for active in combinations(range(len(rows)), g):
            solution = solve_square([rows[i] for i in active], [bounds[i] for i in active])
            if solution is None or sum(solution) <= g - 1:
                continue
            if all(sum(a * b for a, b in zip(row, solution)) <= bound
                   for row, bound in zip(rows, bounds)):
                smallest = min(smallest, sum(counts))
                break
    assert smallest == 7


if __name__ == "__main__":
    check_support_by_enumeration()
    for parameter in range(3, 17):
        check_family(parameter)
    print("PASS: exact support enumeration for g=3; constructions and girths for g=3..16.")
