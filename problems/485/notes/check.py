"""Finite consistency checks for the two formulas used in the research note.

The path counts use exact integers. The heat-kernel comparisons use double
precision and an explicit tolerance. Neither test decides an asymptotic claim.
"""

from itertools import product
from math import cos, exp, pi, sqrt
import numpy as np


def torus(shape):
    vertices = list(product(*(range(n) for n in shape)))
    index = {x: i for i, x in enumerate(vertices)}
    adjacency = np.zeros((len(vertices), len(vertices)), dtype=int)
    for i, x in enumerate(vertices):
        for axis, size in enumerate(shape):
            for step in (-1, 1):
                y = list(x)
                y[axis] = (y[axis] + step) % size
                adjacency[i, index[tuple(y)]] = 1
    return vertices, adjacency


def direct_counts(adjacency, radius):
    neighbors = [np.flatnonzero(row) for row in adjacency]
    paths = {(-1, 0): 1}
    for _ in range(radius):
        next_paths = {}
        for (previous, current), count in paths.items():
            for target in neighbors[current]:
                if target != previous:
                    edge = (current, target)
                    next_paths[edge] = next_paths.get(edge, 0) + count
        paths = next_paths
    counts = np.zeros(len(adjacency), dtype=int)
    for (_, end), count in paths.items():
        counts[end] += count
    return counts


def check_path_counts():
    radii = 0
    for shape in [(3, 3), (4, 4), (4, 5)]:
        _, adjacency = torus(shape)
        degree = sum(adjacency[0])
        identity = np.eye(len(adjacency), dtype=int)
        counts = [identity, adjacency, adjacency @ adjacency - degree * identity]
        for _ in range(3, 11):
            counts.append(adjacency @ counts[-1] - (degree - 1) * counts[-2])
        for r, matrix in enumerate(counts):
            assert np.array_equal(matrix[0], direct_counts(adjacency, r))
            total = degree * (degree - 1) ** (r - 1) if r else 1
            assert matrix[0].sum() == total
            assert np.trace(matrix @ matrix) == len(matrix) * sum(matrix[0] ** 2)
            radii += 1
    return radii


def kernel_from_origin(adjacency):
    degree = adjacency[0].sum()
    eigenvalues, basis = np.linalg.eigh(adjacency / degree)

    def row(t):
        return (basis[0] * np.exp(-t * (1 - eigenvalues))) @ basis.T

    return row


def distance(p):
    return np.abs(p - 1 / len(p)).sum() / 2


def check_covers():
    comparisons = 0
    for base_shape, multipliers in [((3, 3), (2, 1)), ((4, 3), (2, 2))]:
        upstairs = tuple(n * k for n, k in zip(base_shape, multipliers))
        base, base_adjacency = torus(base_shape)
        cover, cover_adjacency = torus(upstairs)
        base_heat = kernel_from_origin(base_adjacency)
        cover_heat = kernel_from_origin(cover_adjacency)
        fibers = [base.index(tuple(x % n for x, n in zip(v, base_shape))) for v in cover]
        sheets = len(cover) // len(base)

        # A torus character factors through the base precisely when each
        # frequency is a multiple of the corresponding sheet multiplier.
        transverse_gap = min(
            1 - sum(cos(2 * pi * j / n) for j, n in zip(freq, upstairs)) / len(freq)
            for freq in product(*(range(n) for n in upstairs))
            if any(j % k for j, k in zip(freq, multipliers))
        )
        for t in (0, 0.125, 0.5, 1, 2, 3, 5, 8, 13):
            coarse = base_heat(t)
            fine = cover_heat(t)
            projected = np.bincount(fibers, weights=fine, minlength=len(base))
            assert np.max(np.abs(projected - coarse)) < 1e-12
            assert distance(coarse) <= distance(fine) + 1e-12
            for s in (0, 0.125, 0.5, 1, 2, 4, 8, 16, 32):
                upper = distance(coarse) + sqrt(sheets - 1) * exp(-transverse_gap * s) / 2
                assert distance(cover_heat(t + s)) <= upper + 1e-12
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    print("Exact path-count and trace checks:", check_path_counts())
    print("Finite-time cover inequality checks:", check_covers())
