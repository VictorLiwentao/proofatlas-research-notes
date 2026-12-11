"""Exhaustively check the forest certificate for all labeled trees on 3..5 vertices."""
from fractions import Fraction
from itertools import product


def prufer_tree(code, n):
    degrees = [1 + code.count(v) for v in range(n)]
    edges = []
    for v in code:
        leaf = next(w for w in range(n) if degrees[w] == 1)
        edges.append((leaf, v))
        degrees[leaf] -= 1
        degrees[v] -= 1
    edges.append(tuple(v for v in range(n) if degrees[v] == 1))
    return edges


def tree_data(n, edges):
    forests = []
    for chosen in range(1 << len(edges)):
        deg = [0] * n
        for i, (u, v) in enumerate(edges):
            if (chosen >> i) & 1:
                deg[u] += 1
                deg[v] += 1
        if max(deg) <= 2:
            forests.append(deg)
    cuts = []
    for removed in range(1 << n):
        live = {v for v in range(n) if not (removed >> v) & 1}
        adj = {v: set() for v in live}
        for u, v in edges:
            if u in live and v in live:
                adj[u].add(v)
                adj[v].add(u)
        parts = []
        while live:
            stack = [live.pop()]
            component = 0
            while stack:
                v = stack.pop()
                component |= 1 << v
                new = adj[v] & live
                stack.extend(new)
                live.difference_update(new)
            parts.append(component)
        cuts.append((removed.bit_count(), {v: len(nb) for v, nb in adj.items()}, parts))
    return forests, cuts


def run():
    cases = obstructed = 0
    for n in range(3, 6):
        for code in product(range(n), repeat=n - 2):
            forests, cuts = tree_data(n, prufer_tree(code, n))
            for marks in range(1 << n):
                if marks.bit_count() < 2:
                    continue
                interior = [v for v in range(n) if not (marks >> v) & 1]
                b = min(sum(2 - degree[v] for v in interior) for degree in forests)
                dual = max(sum(max(0, 2 - degree[v]) for v in interior if v in degree) - 2 * size
                           for size, degree, _ in cuts)
                assert b == dual
                cases += 1
                if b:
                    obstructed += 1
                    ratios = []
                    for size, _, parts in cuts:
                        orphan = sum(not component & marks for component in parts)
                        if orphan:
                            ratios.append(Fraction(2 * size + b, 2 * orphan))
                    assert min(ratios) <= Fraction(3, 2)
    print(f'Checked {cases} marked trees; {obstructed} had positive endpoint deficit.')


if __name__ == '__main__':
    run()
