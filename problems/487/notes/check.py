"""Direct finite-group homomorphism counts for the three-power relation."""
from collections import Counter
from itertools import permutations


def count(elements, identity, mul, inv, exponents=(2, 3, 5)):
    def power(a, k):
        b = identity
        for _ in range(k):
            b = mul(b, a)
        return b

    left, middle, right = [
        Counter(power(a, k) for a in elements) for k in exponents
    ]
    return sum(
        nx * ny * right[inv(mul(x, y))]
        for x, nx in left.items() for y, ny in middle.items()
    )


def alternating_group(degree):
    def even(p):
        return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0

    elements = [p for p in permutations(range(degree)) if even(p)]
    identity = tuple(range(degree))
    mul = lambda a, b: tuple(a[i] for i in b)
    inv = lambda a: tuple(a.index(i) for i in identity)
    return elements, identity, mul, inv


def affine_group(prime):
    elements = [(u, a) for u in range(prime) for a in range(1, prime)]
    def mul(x, y):
        u, a = x
        v, b = y
        return (u + a * v) % prime, a * b % prime

    def inv(x):
        u, a = x
        b = pow(a, -1, prime)
        return -u * b % prime, b

    return elements, (0, 1), mul, inv


if __name__ == '__main__':
    for name, data in [('A4', alternating_group(4)), ('A5', alternating_group(5)),
                       ('Aff(F31)', affine_group(31))]:
        result = count(*data)
        baseline = len(data[0]) ** 2
        print(f'{name}: {result:,} homomorphisms; free baseline {baseline:,}')
        if name == 'A4':
            assert result == baseline
        if name.startswith('Aff'):
            assert result == baseline + 8 * (31**3 - 31**2)


def check_infinitesimal_obstruction():
    """Enumerate affine powers over F31[X,Y]/(X,Y)^2 for the (2,3,5) relation."""
    prime = 31
    zero, one = (0, 0, 0), (1, 0, 0)

    def add(a, b):
        return tuple((x + y) % prime for x, y in zip(a, b))

    def mul(a, b):
        x, u, v = a
        y, w, z = b
        return (x*y % prime, (x*w + u*y) % prime, (x*z + v*y) % prime)

    def compose(f, g):
        v, s = f
        w, t = g
        return add(v, mul(s, w)), mul(s, t)

    exponents = (2, 3, 5)
    roots = (30, 5, 2)
    directions = ((1, 0), (0, 1), (-2*pow(5, -1, prime), -3*pow(5, -1, prime)))
    powers = []
    for exponent, root, (u, v) in zip(exponents, roots, directions):
        assert root != 1 and pow(root, exponent, prime) == 1
        scalar = (root, u*root % prime, v*root % prime)
        choices = []
        for translation in range(prime):
            # Nonconstant translation terms also exercise the nilpotent arithmetic.
            f = ((translation, (translation**2 + 1) % prime, 7), scalar)
            acc = (zero, one)
            for _ in range(exponent):
                acc = compose(acc, f)
            choices.append(acc)
        powers.append(choices)

    legal = set()
    for a, left in enumerate(powers[0]):
        for b, middle in enumerate(powers[1]):
            product = compose(left, middle)
            for c, right in enumerate(powers[2]):
                if compose(product, right) == (zero, one):
                    legal.add((a, b, c))
    common_fixed_point = {
        tuple(t * (root - 1) % prime for root in roots) for t in range(prime)
    }
    assert legal == common_fixed_point
    print(f'First-order affine test: {len(legal)} legal residues out of {prime**3:,}; all share a fixed point.')


if __name__ == '__main__':
    check_infinitesimal_obstruction()
