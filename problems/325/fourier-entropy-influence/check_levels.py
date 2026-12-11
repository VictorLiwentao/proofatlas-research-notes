"""Integer Walsh checks for the separated-levels note, using Python and NumPy."""
from fractions import Fraction
import numpy as np


def walsh(rows):
    data = np.array(rows, dtype=np.int64, copy=True)
    length = data.shape[-1]
    step = 1
    while step < length:
        paired = data.reshape(-1, length // (2 * step), 2, step)
        a = paired[:, :, 0].copy()
        b = paired[:, :, 1].copy()
        paired[:, :, 0] = a + b
        paired[:, :, 1] = a - b
        step *= 2
    return data


def check_all_four_bits():
    n = 4
    size = 1 << n
    masks = np.arange(size)
    degrees = np.array([int(mask).bit_count() for mask in masks])
    levels = [np.flatnonzero(degrees == i) for i in range(n+1)]
    count = two_level = 0
    for start in range(0, 1 << size, 512):
        truth = 1 - 2 * ((np.arange(start, start + 512)[:, None] >> masks) & 1)
        spectra = walsh(truth)
        mass = spectra ** 2
        present = np.column_stack([mass[:, indices].sum(axis=1) > 0 for indices in levels])
        two_level += int(np.sum(present[:, 1:].sum(axis=1) == 2))
        for s, indices in enumerate(levels):
            # Apply all occupied levels exceeding s as exact integer filters.
            multiplier = np.full(len(truth), 1 << s, dtype=np.int64)
            for u in range(s+1, n+1):
                multiplier *= np.where(present[:, u], 2*(u-s), 1)
            assert np.all(multiplier[:, None] * spectra[:, indices] % size == 0)
            for mask in indices:
                supersets = (masks & mask) == mask
                assert np.all(size * abs(spectra[:, mask]) <= (1 << s) * mass[:, supersets].sum(axis=1))
        count += len(truth)
    return count, two_level


def check_code(m):
    n = (1 << m) - 1
    # The row-space description checks all m through 10 without a cube of 2**1023 sites.
    k = 1 << (m-1)
    for row in range(1, n+1):
        assert sum((col & row).bit_count() % 2 for col in range(1, n+1)) == k
    p = Fraction(1, 1 << m)
    assert (1-p)**2 + p**2 + 2 * n * p**2 == 1
    assert (1-p)**2 + p**2 + (k+1) * 2 * n * p**2 == 2-p
    if m <= 3:
        size = 1 << (n+2)
        truth = []
        for x in range(size):
            syn = 0
            for j in range(n):
                if (x >> j) & 1:
                    syn ^= j+1
            read_bit = n+1 if syn == 0 else n
            truth.append(1 - 2*((x >> read_bit) & 1))
        coefs = walsh(truth)
        assert Fraction(int(coefs[1 << n]), size) == 1-p
        assert Fraction(int(coefs[1 << (n+1)]), size) == p
        assert {i.bit_count() for i in np.flatnonzero(coefs).tolist()} == {1, k+1}


if __name__ == '__main__':
    count, two = check_all_four_bits()
    print(f"Checked lattice and simultaneous derivative bounds on all {count} four-bit truth tables.")
    print(f"Of these, {two} occupy exactly two positive levels.")
    for m in range(2, 11):
        check_code(m)
    print("Checked all nonzero syndrome rows for m=2 through 10 and direct transforms for m=2,3.")
