"""Finite checks for the permutation lift and an optimal pentagon code."""
from itertools import combinations, permutations, product
from math import factorial


def alpha(vertices, confusable):
    # Maximum clique in the distinguishability graph, by inclusion/exclusion.
    compatible = [
        sum(1 << j for j, w in enumerate(vertices) if not confusable(v, w))
        for v in vertices
    ]
    best = 0
    def search(chosen, candidates):
        nonlocal best
        best = max(best, chosen)
        while candidates and chosen + candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            search(chosen+1, candidates & compatible[bit.bit_length()-1])
    search(0, (1 << len(vertices))-1)
    return best


def test_lifts():
    pairs = list(combinations(range(3), 2))
    cases = 0
    for flags in product((0, 1), repeat=len(pairs)):
        edges = {e for f, e in zip(flags, pairs) if f}
        def confusable(v, w):
            return all(x == y or tuple(sorted((x,y))) in edges for x,y in zip(v,w))
        for base in [(0,0,1), (0,1,2), (0,0,1,2)]:
            group = list(permutations(range(len(base))))
            orbit = {g: tuple(base[i] for i in g) for g in group}
            words = sorted(set(orbit.values()))
            assert len(group) == factorial(len(base))
            assert alpha(words, confusable) == alpha(group, lambda g,h: confusable(orbit[g],orbit[h]))
            if len(base) == 3:
                word_pairs = list(product(words,repeat=2))
                group_pairs = list(product(group,repeat=2))
                def conf_pair(a,b):
                    return all(confusable(x,y) for x,y in zip(a,b))
                def project(pair):
                    return tuple(orbit[g] for g in pair)
                assert alpha(word_pairs,conf_pair) == alpha(group_pairs,lambda a,b: conf_pair(project(a),project(b)))
            cases += 1
    return cases


def test_uniform_code():
    # Projective directions in F5^3 give exact pairwise uniformity.
    alphabet = range(5)
    seeds = list(product(alphabet, repeat=3))
    directions = [v for v in seeds if any(v) and next(i for i in v if i) == 1]
    data = [(1,0,0),(0,1,0)]
    header = [v for v in directions if v not in data]
    def dot(v,w):
        return sum(a*b for a,b in zip(v,w)) % 5
    # Choose scalings of the header columns to distinguish every seed
    # difference on the pentagon. The seed is just for reproducibility.
    from random import Random
    rng = Random(294)
    for _ in range(100):
        scales = [rng.randrange(1,5) for _ in header]
        if all(any(scale*dot(v,col)%5 in (2,3) for scale,col in zip(scales,header))
               for v in seeds if any(v)):
            break
    else:
        raise AssertionError('no distinguishing header found')
    base = [(a,(2*a)%5) for a in alphabet]
    assert all(any((a-b)%5 in (2,3) for a,b in zip(x,y)) for x,y in combinations(base,2))
    code = [tuple((x+dot(seed,col))%5 for x,col in zip(word,data)) +
            tuple(scale*dot(seed,col)%5 for scale,col in zip(scales,header))
            for seed in seeds for word in base]
    assert len(set(code)) == 625
    from collections import Counter
    for i,j in combinations(range(len(directions)),2):
        counts = Counter((v[i],v[j]) for v in code)
        assert len(counts) == 25 and set(counts.values()) == {25}
    print('Pentagon construction: 625 independent words, all 465 coordinate pairs exactly uniform.')


if __name__ == '__main__':
    print(f'Checked lift independence numbers in {test_lifts()} instances, including 16 square comparisons.')
    test_uniform_code()
