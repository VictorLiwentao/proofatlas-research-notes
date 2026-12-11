"""Exhaust the quadratic translation lemma in dimension four over F_2.

A squarefree prime product with at most two factors corresponds to a vector of
Hamming weight at most two. The check includes singular polar forms and repeated
points modulo their radicals. All computations here use exact bit arithmetic.
"""

from itertools import combinations, combinations_with_replacement

dimension = 4
vectors = range(1 << dimension)
pairs = tuple(combinations(range(dimension), 2))
sparse = tuple(t for t in vectors if t.bit_count() <= 2)
triples = tuple(combinations_with_replacement(vectors, 3))


def parity(n):
    return n.bit_count() & 1


def run():
    signatures = [
        sum(((x >> i) & (x >> j) & 1) << k for k, (i, j) in enumerate(pairs))
        for x in vectors
    ]
    linear_maps = [[parity(s & x) for x in vectors] for s in vectors]
    checks = 0
    for coefficients in range(1 << len(pairs)):
        homogeneous = [parity(coefficients & mask) for mask in signatures]
        radical = [
            r for r in vectors if all(
                homogeneous[r ^ x] == homogeneous[r] ^ homogeneous[x] for x in vectors
            )
        ]
        for linear in linear_maps:
            values = [a ^ b for a, b in zip(linear, homogeneous)]
            correction = next(
                f for f in linear_maps if all(f[r] == values[r] for r in radical)
            )
            fingerprints = [
                sum(values[x ^ t] << i for i, t in enumerate(sparse)) for x in vectors
            ]
            for a, b, c in triples:
                if correction[a] == correction[b] == correction[c]:
                    unequal = ((fingerprints[a] ^ fingerprints[b]) |
                               (fingerprints[a] ^ fingerprints[c]))
                    assert unequal != (1 << len(sparse)) - 1
                    checks += 1
    print(f"Checked {1 << (len(pairs) + dimension)} quadratic functions and "
          f"{checks} qualifying unordered triples with repetition.")


if __name__ == "__main__":
    run()
