"""Check both hypotheses of the block criterion against all labelled four-point families."""

from itertools import combinations
from collections import Counter


def members(mask):
    return [s for s in range(16) if (mask >> s) & 1]


def swap(s, i, j):
    if bool(s & (1 << i)) != bool(s & (1 << j)):
        s ^= (1 << i) | (1 << j)
    return s


def main():
    points = range(16)
    # Every upset of a subposet is the trace of its upward closure in the cube.
    upper_masks = [
        mask for mask in range(1 << 16)
        if all((mask >> (s | (1 << j))) & 1 for s in members(mask) for j in range(4))
    ]
    assert len(upper_masks) == 168
    counts = Counter()
    for a in range(1, 5):
        block = (1 << a) - 1
        score = [2 * (s & block).bit_count() - a for s in points]
        totals = [0] * (1 << 16)
        for mask in range(1, 1 << 16):
            bit = mask & -mask
            totals[mask] = totals[mask ^ bit] + score[bit.bit_length() - 1]
        for mask in range(2, 1 << 16):
            family = members(mask)
            if any(not (mask >> (s | t)) & 1 for s, t in combinations(family, 2)):
                continue
            if any(not (mask >> swap(s, i, i + 1)) & 1 for s in family for i in range(a - 1)):
                continue
            contains = any(s and s & block == s for s in family)
            hits = all(s == 0 or (s & block) for s in family)
            if contains or hits:
                assert all(totals[mask & u] >= 0 for u in upper_masks), (a, family)
                counts[a] += 1
    print("Eligible families for one fixed block of each size:", dict(counts))


if __name__ == "__main__":
    main()
