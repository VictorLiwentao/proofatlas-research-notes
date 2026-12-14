"""Prime-free counting rule on orbits of singleton letters. Python 3.10+.

The two compressed axes are the first and second. A zero on either means
a letter occurring once. The selected objects are *orbit patterns*, not
the leading labeled boards used in the tableau correspondence.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import sys


def patterns(a, b, c):
    """List each pattern once. A repeated one-star cell forces zero."""
    def reduced(x):
        return {i: m for i, m in enumerate(x, 1) if m > 1}

    A, B = reduced(a), reduced(b)
    C = dict(enumerate(c, 1))
    special = [(i, j, k) for i, j, k in product([0, *A], [0, *B], C) if i or j]
    # Sort exceptions so cells consuming both margins are considered first.
    special.sort(key=lambda v: (0 in v, v))
    cells = []

    def visit(start, r, s, available):
        if not r and not s:
            yield tuple((0, 0, k) for k in C for _ in range(C[k])) + tuple(sorted(cells))
            return
        if max(r, s) > available:
            return
        for pos in range(start, len(special)):
            i, j, k = special[pos]
            if (i and not A[i]) or (j and not B[j]) or not C[k]:
                continue
            if i:
                A[i] -= 1
            if j:
                B[j] -= 1
            C[k] -= 1
            cells.append((i, j, k))
            # A cell with exactly one star cannot occur twice.
            yield from visit(pos + int(not i or not j), r - bool(i), s - bool(j), available-1)
            cells.pop()
            if i:
                A[i] += 1
            if j:
                B[j] += 1
            C[k] += 1

    yield from visit(0, sum(A.values()), sum(B.values()), sum(a))


def lift(pattern, limits):
    next_id = list(limits)
    board = []
    for cell in pattern:
        v = list(cell)
        for axis in (0, 1):
            if not v[axis]:
                next_id[axis] += 1
                v[axis] = next_id[axis]
        board.append(tuple(v))
    return tuple(board)


def project(board, limits):
    def collapse(cell):
        return tuple(x if i == 2 or x <= limits[i] else 0
                     for i, x in enumerate(cell))

    pairs = sorted((collapse(cell), cell) for cell in board)
    sign = 1
    for axis in (0, 1):
        labels = [v[axis] for pat, v in pairs if not pat[axis]]
        if sum(x > y for i, x in enumerate(labels) for y in labels[i+1:]) % 2:
            sign = -sign
    return tuple(pat for pat, v in pairs), sign


def replace(v, i, s):
    return v[:i] + (s,) + v[i+1:]


def labels(board, limits):
    for axis in range(3):
        for j, v in enumerate(board):
            s = v[axis]
            if s == 1:
                continue
            t = board
            if axis < 2 and s > limits[axis]:
                # The only transition to test from a singleton is the
                # first singleton into the last nonsingleton. Bring each
                # possible source occurrence to this fixed letter.
                first = limits[axis] + 1
                if first == 1:
                    continue
                t = tuple(replace(u, axis, first if u[axis] == s else s)
                          if u[axis] in (s, first) else u for u in t)
                s = first
            yield axis, s, tuple(sorted(t[:j] + (replace(t[j], axis, s-1),) + t[j+1:]))


def equation(label, limits, index):
    axis, s, target = label
    row = Counter()
    for v in sorted(set(target)):
        if v[axis] != s - 1:
            continue
        u = replace(v, axis, s)
        src = list(target)
        src[src.index(v)] = u
        pat, sign = project(src, limits)
        if pat in index:
            # Marks live on the source, not on the target.
            row[index[pat]] += sign * src.count(u)
    return {j: Fraction(x) for j, x in row.items() if x}


def selected(a, b, c):
    if (sum(a) != sum(b) or sum(a) != sum(c) or
            any(list(v) != sorted(v, reverse=True) or any(x <= 0 for x in v)
                for v in (a, b, c))):
        raise ValueError('Expected three partitions of the same size')
    # At least n-k pairs consist of two singleton letters. After
    # compression they are a repeated symbol in a strict-column tableau.
    k = sum(x for v in (a, b) for x in v if x > 1)
    if c and c[0] < sum(a) - k:
        return []
    limits = tuple(sum(x > 1 for x in v) for v in (a, b))
    pats = sorted(patterns(a, b, c))
    index = {v: i for i, v in enumerate(pats)}
    pivots = {}
    seen = set()
    for pat in pats:
        for label in labels(lift(pat, limits), limits):
            if label in seen:
                continue
            seen.add(label)
            row = equation(label, limits, index)
            while row:
                j = min(row)
                h = row[j]
                if j not in pivots:
                    pivots[j] = {i: x/h for i, x in row.items()}
                    break
                for i, x in pivots[j].items():
                    y = row.get(i, 0) - x*h
                    if y:
                        row[i] = y
                    else:
                        row.pop(i, None)
    return [v for i, v in enumerate(pats) if i not in pivots]


if __name__ == '__main__':
    x, y, z = (tuple(map(int, v.split(','))) for v in sys.argv[1:])
    result = selected(x, y, z)
    print('Count:', len(result))
    for v in result:
        print(v)
