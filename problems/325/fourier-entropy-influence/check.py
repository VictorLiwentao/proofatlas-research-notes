"""Checks for the research note. Run with Python 3, NumPy, and mpmath."""
from itertools import combinations_with_replacement, product
from math import log
import mpmath
import numpy as np


def require_close(left, right):
    np.testing.assert_allclose(left, right, rtol=2e-12, atol=2e-12)


def spectral_law(truth):
    values = np.array(truth, dtype=float)
    n = len(values)
    block = 1
    while block < n:
        pairs = values.reshape(-1, 2, block)
        a = pairs[:, 0, :].copy()
        b = pairs[:, 1, :].copy()
        pairs[:, 0, :] = a + b
        pairs[:, 1, :] = a - b
        block *= 2
    return (values / n) ** 2


def entropy(prob):
    positive = prob[prob > 0]
    return -np.dot(positive, np.log2(positive))


def subsets(n):
    return np.array([[(mask >> j) & 1 for j in range(n)] for mask in range(1 << n)])


def check_averaged_thresholds(constant):
    count = 0
    for n in range(1, 7):
        cube = subsets(n)
        degrees = cube.sum(axis=1)
        for weights in combinations_with_replacement(range(1, 5), n):
            total = sum(weights)
            score = cube @ weights
            integrated_entropy = integrated_influence = 0.0
            for t in range(1, total + 1):
                law = spectral_law(2 * (score >= t) - 1)
                integrated_entropy += entropy(law)
                integrated_influence += law @ degrees
            require_close(integrated_influence, total)
            assert integrated_entropy <= constant * total + 1e-12
            count += 1
    return count


def check_walks():
    count = 0
    for m in [3, 5, 7]:
        freq = np.arange(m)
        cube = subsets(3)
        for steps in [(1, 1, 2), (1, 2, 4), (0, 1, m - 1)]:
            q = np.sin(np.pi * freq[:, None] * np.array(steps) / m) ** 2
            q = np.clip(q, 0, 1)
            kernel = np.where(cube[None, :, :], q[:, None, :], 1 - q[:, None, :]).prod(axis=2)
            score = cube @ steps
            for signs in product([-1, 1], repeat=m):
                g = np.array(signs)
                weight = abs(np.fft.fft(g) / m) ** 2
                observed = np.mean([spectral_law(g[(z + score) % m]) for z in range(m)], axis=0)
                require_close(observed, weight @ kernel)
                for i, step in enumerate(steps):
                    conditional_entropy = sum(w * entropy(np.array([v, 1-v])) for w, v in zip(weight, q[:, i]))
                    disagreement = np.mean(g != np.roll(g, -step))
                    require_close(weight @ q[:, i], disagreement)
                    assert conditional_entropy <= 2 / log(2) * disagreement + 1e-12
                count += 1
    return count


def check_registers():
    count = 0
    for r in range(1, 5):
        m = 1 << r
        n = 3
        cube = subsets(n + r)
        word = cube[:, n:] @ (1 << np.arange(r))
        degree = cube.sum(axis=1)
        for weights in combinations_with_replacement(range(m), n):
            score = cube[:, :n] @ weights + word
            for offset in range(m // 2):
                law = spectral_law(2 * ((score + offset) % m < m // 2) - 1)
                assert entropy(law) <= 4 * (law @ degree) + 1e-12
                # y bits occupy the high r positions of the spectral mask.
                word_law = law.reshape(m, 1 << n).sum(axis=1)
                require_close(word_law[:m // 2], 0)
                for bit in range(r - 1):
                    group = word_law[m // 2 + (1 << bit)::1 << (bit + 1)]
                    require_close(group, np.full(len(group), group[0]))
                count += 1
    return count


def check_transfer():
    # Ten prime-cycle embeddings with a mixture of nearby good and bad starts.
    checked = 0
    for b, prime in [(2, 19), (4, 263)]:
        cube = subsets(3)
        steps = b ** np.arange(3)
        indices = np.arange(prime)
        digits = indices[:, None] // steps % b
        words = (digits % 2) @ (1 << np.arange(3))
        examples = [1, 9, 23, 105, 151]
        for truth_mask in examples:
            truth = np.array([1 if truth_mask & (1 << j) else -1 for j in range(8)])
            law = spectral_law(truth)
            lifted = truth[words]
            for z in indices[(indices + sum(steps) < prime) & np.all(digits < b - 1, axis=1)]:
                require_close(spectral_law(lifted[z + cube @ steps]), law)
                checked += 1
    return checked


def check_rare_coordinate():
    for dimension in [2, 4, 6, 8]:
        cube = subsets(dimension)
        signs = (-1) ** (cube[:, ::2] * cube[:, 1::2]).sum(axis=1)
        flipped = signs.copy()
        flipped[0] *= -1
        law = spectral_law(np.concatenate([signs, flipped])).reshape(2, -1)
        probability = 2.0 ** -dimension
        require_close(law[1].sum(), probability)
        expected = probability / (1 - 2 * signs * probability**0.5 + 2 * probability)
        require_close(law[1] / law.sum(axis=0), expected)


if __name__ == "__main__":
    mp = mpmath.mp
    mp.dps = 50
    hidden = mp.log(mp.pi**2 / 8, 2) + 2 * (-mp.diff(mp.zeta, 2) / (mp.zeta(2)*mp.log(2)) - mp.mpf(1)/3)
    constant = 2 / mp.log(2) + hidden
    print("Average threshold bound =", mp.nstr(constant, 25))
    print("Threshold weight lists checked =", check_averaged_thresholds(float(constant)))
    print("Walk and coloring cases checked =", check_walks())
    print("Modular word functions checked =", check_registers())
    print("Carry-free embeddings checked =", check_transfer())
    check_rare_coordinate()
    print("Rare-coordinate identities checked in dimensions 2, 4, 6, 8")
