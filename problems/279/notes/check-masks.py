"""Check the endpoint-and-defect example with the normalized Hecke recurrence."""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

identity = (1, 2, 3, 4)


def multiply(w, s):
    v = list(w)
    v[s], v[s + 1] = v[s + 1], v[s]
    return tuple(v)


def reduced_word(w):
    if w == identity:
        return ()
    s = next(i for i in range(3) if w[i] > w[i + 1])
    return reduced_word(multiply(w, s)) + (s,)


@lru_cache(None)
def canonical(w):
    if w == identity:
        return {(identity, 0): 1}
    s = reduced_word(w)[-1]
    v = multiply(w, s)
    result = Counter()
    for (x, j), coeff in canonical(v).items():
        result[multiply(x, s), j] += coeff
        result[x, j + (1 if x[s] < x[s + 1] else -1)] += coeff
    for x in permutations(identity):
        correction = canonical(v).get((x, 1), 0)
        if x[s] > x[s + 1] and correction:
            for (y, j), coeff in canonical(x).items():
                result[y, j] -= correction * coeff
    return {key: coeff for key, coeff in result.items() if coeff}


def main():
    w = (4, 2, 3, 1)
    word = reduced_word(w)
    assert word == (0, 1, 2, 1, 0)
    found = []
    for mask in product((False, True), repeat=len(word)):
        x = identity
        defect = 0
        for s, keep in zip(word, mask):
            if keep:
                x = multiply(x, s)
            else:
                defect += 1 if x[s] < x[s + 1] else -1
        if x == identity and defect == 3:
            found.append(''.join('1' if bit else '0' for bit in mask))
    assert found == ['01010', '10001']
    assert {j: c for (x, j), c in canonical(w).items() if x == identity} == {3: 1, 5: 1}
    print("The two defect-three masks contribute only one canonical-basis coefficient.")


if __name__ == '__main__':
    main()
