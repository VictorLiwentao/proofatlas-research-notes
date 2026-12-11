"""Exact finite checks for the two protocols in README.md. Requires SymPy."""

from functools import lru_cache
from itertools import combinations, product

from sympy import Matrix


def subsets(universe):
    return [frozenset(group) for size in range(1, len(universe) + 1)
            for group in combinations(universe, size)]


def membership(rectangle, row, col):
    rows, cols = rectangle
    return row in rows and col in cols


def combine_terms(rectangles, size):
    for group in combinations(rectangles, size):
        rows, cols = group[0]
        for other_rows, other_cols in group[1:]:
            rows = rows & other_rows
            cols = cols & other_cols
        if rows and cols:
            yield rows, cols


def cancellation_list(positive, negative, maximum):
    ordered = []
    for level in range(maximum, -1, -1):
        ordered.extend((rect, 1) for rect in combine_terms(positive, level + 1))
        if level:
            ordered.extend((rect, 0) for rect in combine_terms(negative, level))
    return ordered


def evaluate(ordered, default, row, col):
    return next((bit for rect, bit in ordered if membership(rect, row, col)), default)


@lru_cache(maxsize=None)
def exact_rank(values):
    return Matrix(values).rank()


def rank_on(matrix, rows, cols):
    return exact_rank(tuple(tuple(matrix[i][j] for j in sorted(cols)) for i in sorted(rows)))


def verify_strip_protocol(matrix, ordered, default, rows, cols):
    k = rank_on(matrix, rows, cols)
    if k <= 1:
        active_rows = {i for i in rows if any(matrix[i][j] for j in cols)}
        active_cols = {j for j in cols if any(matrix[i][j] for i in rows)}
        assert all(matrix[i][j] == int(i in active_rows and j in active_cols)
                   for i, j in product(rows, cols))
        return

    initial = set(product(rows, cols))
    strips = []
    row_indices = {}
    col_indices = {}
    for index, ((a, b), bit) in enumerate(ordered):
        a = rows & a
        b = cols & b
        if not a or not b:
            continue
        assert all(matrix[i][j] == bit for i, j in product(a, b))
        if rank_on(matrix, a, cols) <= (k + 1) // 2:
            strips.append((index, a, cols))
            row_indices.update((i, index) for i in a)
            rows = rows - a
        else:
            assert rank_on(matrix, rows, b) <= (k + 1) // 2
            strips.append((index, rows, b))
            col_indices.update((j, index) for j in b)
            cols = cols - b

    for index, a, b in strips:
        for i, j in product(a, b):
            assert min(row_indices.get(i, len(ordered)),
                       col_indices.get(j, len(ordered))) == index
            initial.remove((i, j))
        verify_strip_protocol(matrix, ordered, default, a, b)
    assert initial == set(product(rows, cols))
    assert all(matrix[i][j] == default for i, j in initial)


def check_signed_decompositions():
    domain = frozenset(range(2))
    rectangles = list(product(subsets(domain), repeat=2))
    valid = 0
    for signs in product((-1, 0, 1), repeat=len(rectangles)):
        positive = [rect for rect, sign in zip(rectangles, signs) if sign == 1]
        negative = [rect for rect, sign in zip(rectangles, signs) if sign == -1]
        maximum = 0
        matrix = [[0, 0], [0, 0]]
        for i, j in product(domain, repeat=2):
            p = sum(membership(rect, i, j) for rect in positive)
            q = sum(membership(rect, i, j) for rect in negative)
            matrix[i][j] = p - q
            maximum = max(maximum, q)
        if any(bit not in (0, 1) for row in matrix for bit in row):
            continue
        valid += 1
        ordered = cancellation_list(positive, negative, maximum)
        assert all(evaluate(ordered, 0, i, j) == matrix[i][j]
                   for i, j in product(domain, repeat=2))
        verify_strip_protocol(matrix, ordered, 0, domain, domain)
    return valid


def check_lists():
    domain = frozenset(range(2))
    labeled = list(product(product(subsets(domain), repeat=2), (0, 1)))
    total = 0
    for length in range(4):
        for ordered in product(labeled, repeat=length):
            for default in (0, 1):
                matrix = [[evaluate(ordered, default, i, j) for j in domain] for i in domain]
                verify_strip_protocol(matrix, ordered, default, domain, domain)
                total += 1
    return total


def check_higher_ranks():
    domain = frozenset(range(5))
    for matrix in ([[int(i == j) for j in domain] for i in domain],
                   [[int(i != j) for j in domain] for i in domain],
                   [[int(i <= j) for j in domain] for i in domain]):
        ordered = [((frozenset({i}), frozenset(j for j in domain if matrix[i][j])), 1)
                   for i in domain]
        assert rank_on(matrix, domain, domain) == 5
        verify_strip_protocol(matrix, ordered, 0, domain, domain)


if __name__ == '__main__':
    print(f'{check_signed_decompositions()} Boolean signed sums among all 3^9 assignments on 2×2')
    print(f'{check_lists()} labeled lists with defaults on 2×2, lengths 0 through 3')
    check_higher_ranks()
    print('Verified three rank-five examples on every input')
