"""Check the CNF construction and order obstruction directly on a six-cell ladder."""
from itertools import combinations


def minimize(family):
    family = set(map(frozenset, family))
    return {x for x in family if not any(y < x for y in family)}


def grid(rows, cols):
    left, right = set(), set()
    edges = set()
    for i in range(rows):
        for j in range(cols):
            v = i * cols + j
            (right if (i + j) % 2 else left).add(v)
            if i:
                edges.add(frozenset((v, v - cols)))
            if j:
                edges.add(frozenset((v, v - 1)))
    return left, right, edges


def branch(clique, independent, edges, selector):
    terms = edges | set(map(frozenset, combinations(clique, 2)))
    clauses = [frozenset(clique), frozenset([selector])]
    for v in clique:
        neighbors = {w for w in independent if frozenset((v, w)) in edges}
        clauses.append(frozenset((clique - {v}) | neighbors))
    return {term | {selector} for term in terms}, clauses


def subsets(items):
    for size in range(len(items) + 1):
        yield from map(frozenset, combinations(items, size))


def check():
    left, right, edges = grid(2, 3)
    vertices = left | right
    terms1, clauses1 = branch(left, right, edges, 6)
    terms2, clauses2 = branch(right, left, edges, 7)
    terms = terms1 | terms2
    clauses = minimize(a | b for a in clauses1 for b in clauses2)
    hits = [x for x in subsets(vertices | {6, 7}) if all(x & e for e in clauses)]
    assert minimize(hits) == terms
    for x in subsets(vertices | {6, 7}):
        assert (x in hits) == any(term <= x for term in terms)

    # Count distinct restriction functions for each balanced data prefix.
    least = None
    for prefix in map(frozenset, combinations(vertices, len(vertices) // 2)):
        suffixes = list(subsets(vertices - prefix))
        counts = []
        for selector in (6, 7):
            signatures = {
                tuple(any(term <= a | b | {selector} for term in terms) for b in suffixes)
                for a in subsets(prefix)
            }
            counts.append(len(signatures))
        worst_branch = max(counts)
        least = worst_branch if least is None else min(least, worst_branch)
    print(f'{len(terms)} minimal transversals, {len(clauses)} reduced input edges, 256 assignments checked')
    print(f'Minimum over all balanced data cuts of the larger branch residual count: {least}')


if __name__ == '__main__':
    check()
