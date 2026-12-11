"""Check the lower bound in the projective plane over F_7, using integer arithmetic."""
from collections import Counter
from itertools import combinations, permutations, product

p = 7
coordinate = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
fourier = tuple((1, pow(2, t, p), pow(2, 2 * t, p)) for t in range(3))


def cross(u, v):
    return tuple((u[(i+1)%3] * v[(i+2)%3] - u[(i+2)%3] * v[(i+1)%3]) % p
                 for i in range(3))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v)) % p


def normalize(v):
    lead = next(t for t in v if t)
    return tuple(t * pow(lead, -1, p) % p for t in v)


points = sorted({normalize(v) for v in product(range(p), repeat=3) if any(v)})
prefixes = [tuple(cross(e, v) for e, v in zip(coordinate, order))
            for order in permutations(fourier)]
defects = [normalize(cross(L[0], L[1])) for L in prefixes]
assert all(dot(z, L[2]) == 0 for z, L in zip(defects, prefixes))
assert len(set(defects)) == 6
assert all(dot(cross(a, b), c) for a, b, c in combinations(defects, 3))
histogram = Counter()
for base in combinations(points, 3):
    if not dot(cross(base[0], base[1]), base[2]):
        continue
    good = 0
    for lines, z in zip(prefixes, defects):
        accepted = any(all(dot(line, y) for line, y in zip(lines, order))
                       for order in permutations(base))
        assert accepted == (z not in base)
        good += accepted
    histogram[good] += 1
print("Distinct defect points:", defects)
print("Final bases by number of acceptable prefixes:", dict(sorted(histogram.items())))
