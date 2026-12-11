"""Exact check of the finite word lemma, using only integer arithmetic."""
from itertools import product

# Coefficients are in ascending order.
FILTERS = (
    (1,), (1, 1), (1, 1, 1), (1, 0, 1),
    (1, 1, 1, 1), (1, 0, 0, 1),
    (1, 0, 0, 0, 1), (1, 3, 3, 3, 1), (2, 3, 3, 3, 2),
    (1, 1, 1, 1, 1, 1), (-1, -2, -1, 1, 2, 1),
    (1, 0, 0, 0, 0, 0, 0, 0, 0, 1),
)


def has_filtered_suffix(word, v):
    n = len(v)
    if len(word) < 2*n:
        return False
    suffix = word[-2*n:]
    differences = [b-a for a,b in zip(suffix, suffix[1:])]
    return all(sum(a*b for a,b in zip(v, differences[i:])) == 0 for i in range(n))


def check():
    surviving = [()]
    for n in range(1, 37):
        previous = surviving
        extended = [word + (digit,) for word, digit in product(previous, range(3))]
        surviving = [word for word in extended
                     if not any(has_filtered_suffix(word, f) for f in FILTERS)]
    assert previous and not surviving
    assert max(sum(map(abs, f)) for f in FILTERS) == 13
    assert has_filtered_suffix((2,1,0,1,2,1), (1,0,1))
    print("Length 35 survivors:", len(previous))
    print("Length 36 survivors:", len(surviving))
    print("One longest survivor:", ''.join(map(str, previous[0])))


def check_abelian_squares():
    surviving = [()]
    for n in range(1, 9):
        extended = [w + (d,) for w, d in product(surviving, range(3))]
        surviving = [w for w in extended if all(sorted(w[-2*j:-j]) != sorted(w[-j:])
                                                 for j in range(1, n//2 + 1))]
    assert not surviving
    print("Every ternary word of length eight contains an abelian square.")


if __name__ == "__main__":
    check()
    check_abelian_squares()
