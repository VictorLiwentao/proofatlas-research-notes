"""Run with Python 3. Counts and inequalities use integers and Fractions."""
from fractions import Fraction
from itertools import combinations, product


def powerset(items):
    return [frozenset(s) for k in range(len(items) + 1) for s in combinations(items, k)]


def main():
    ordinary = frozenset(range(3))
    tags = frozenset(range(3, 6))
    block = {s | tags for s in powerset(ordinary)}
    for i in ordinary:
        trace = tags - {i + 3}
        block.update(trace | s for s in [*powerset(ordinary - {i}), ordinary])
    assert len(block) == 23
    assert all(x | y in block for x in block for y in block)
    assert all(x | ordinary in block for x in block)
    assert [sum(j in x for x in block) for j in range(6)] == [11]*3 + [18]*3

    # Use Cartesian-product cardinalities; no materialization of millions of sets.
    a = 1 + (2**5 - 1) * 2**18
    b = len(block)**5
    assert a == 8126465 and b == 6436343 and a > b
    half = Fraction(1, 2)
    pairs = [(Fraction(16*2**18, a), Fraction(11, 23)),
             (Fraction(0), Fraction(18, 23)),
             (Fraction(31*2**17, a), Fraction(1))]
    assert all(x < half or x+y < 1 for x, y in pairs)
    (x, y), (u, v) = pairs[0], pairs[2]
    assert (x+u)/2 >= half and (x+y+u+v)/2 >= 1
    assert x + y == Fraction(185860107, 186908695)

    checked = 0
    # Independent exact check of the counting formulas and cube-boundary bound.
    for k in range(1, 5):
        cube = range(1 << k)
        for bits in range(1 << (1 << k)):
            upper = {c for c in cube if bits >> c & 1}
            if any((c | (1 << i)) not in upper for c in upper for i in range(k)):
                continue
            boundary = [sum(c not in upper and (c | (1 << i)) in upper for c in cube)
                        for i in range(k)]
            outside = len(cube) - len(upper)
            assert sum(boundary)*len(cube) >= 2*len(upper)*outside
            family = [(c, lab) for c in cube for lab in (range(4) if c in upper else [0])]
            assert len(family) == len(cube) + 3*len(upper)
            for i in range(k):
                assert sum(1 if c & (1 << i) else -1 for c, lab in family) == 3*boundary[i]
            for j in range(2):
                assert sum(1 if lab & (1 << j) else -1 for c, lab in family) == -outside
            checked += 1
    print(f"Checked block closure, layer counts, the two-coordinate certificate, and {checked} increasing families.")


if __name__ == "__main__":
    main()
