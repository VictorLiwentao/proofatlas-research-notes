"""Exact integer checks for the norm and residue tests in the note."""
from itertools import product
from math import gcd, isqrt
from sympy import factorint, sqrt_mod


def norm_pairs(K, h):
    limit = isqrt(h**4 // (K + 2))
    for x in range(1, limit + 1):
        discriminant = (K*K - 4)*x*x + 4*h**4
        root = isqrt(discriminant)
        y, parity = divmod(root - K*x, 2)
        if not parity and root*root == discriminant and x <= y and gcd(x, y) == 1:
            yield x, y


def norm_pairs_by_residues(K, h):
    modulus = K - 2
    pairs = set()
    for root in sqrt_mod(h**4, modulus, all_roots=True):
        for total in range(root, h*h, modulus):
            if total < 2:
                continue
            prod = (h**4 - total*total) // modulus
            diff_sq = total*total - 4*prod
            if prod <= 0 or diff_sq < 0:
                continue
            diff = isqrt(diff_sq)
            if diff*diff != diff_sq or (total-diff) % 2:
                continue
            x, y = (total-diff)//2, (total+diff)//2
            if gcd(x, y) == 1:
                pairs.add((x, y))
    return pairs


# In the order Z[L], coefficients are stored as (constant, linear), L^2=K L-1.
def mul(z, w, K):
    a,b = z
    c,d = w
    return a*c - b*d, a*d + b*c + K*b*d


def conjugate(z, K):
    a,b = z
    return a+K*b, -b


def normalize(z, K):
    def form(pair):
        a, b = pair
        return b, -a
    # For this test all inputs have positive first embedding and negative conjugate.
    # The unit and negative conjugation move between equivalent representations.
    for _ in range(200):
        a,b = form(z)
        if a > 0 and b > 0 and a <= b and 2*b < K*a:
            return a,b
        if a > b and a > 0 and b > 0:
            z = mul(tuple(-i for i in conjugate(z,K)),(0,1),K)
        elif K*a <= 2*b:
            z = tuple(-i for i in conjugate(z,K))
        else:
            z = mul(z,(K,-1),K)
    raise AssertionError('normalization failed')


def candidates(a, b, m, K, h):
    z = (-b, a)
    found = set()
    for x, y in norm_pairs(K,h):
        gamma = (x,y)
        for g in (gamma, conjugate(gamma,K)):
            w = mul(g,z,K)
            if all(i % (h*h) == 0 for i in w):
                pair = normalize(tuple(i//(h*h) for i in w), K)
                if pair[1] <= m:
                    found.add(pair)
    return found


def splits(m):
    odd = m//2 if m % 2 == 0 else m
    powers = [int(p**e) for p,e in factorint(odd).items()]
    for part in product((False, True), repeat=len(powers)):
        h = g = 1
        for use, power in zip(part, powers):
            if use: h *= power
            else: g *= power
        if 1 < h <= g:
            yield h,g


if __name__ == '__main__':
    # Deliberately use a non-Markov coefficient where a collision really occurs.
    for a,b in [(26,113),(41,58)]:
        assert a*a+b*b+175**2 == 15*a*b
    assert set(norm_pairs(15,7)) == {(5,24)}
    assert set(norm_pairs(15,25)) == {(112,201)}
    assert candidates(26,113,175,15,7) == {(41,58)}
    assert candidates(41,58,175,15,7) == {(26,113)}
    print('Changed coefficient K=15: the test recovers both partners at m=175.')

    assert 5*5+96557**2+1441889**2 == 3*5*96557*1441889
    m,h,s = 1441889,953,43076
    prod, rem = divmod(h**4-s*s,3*m-2)
    disc = s*s-4*prod
    assert rem == 0 and prod == 190257 and disc == 1854780748
    assert isqrt(disc)**2 != disc
    print('Markov coefficient: 43,076 passes the residue check but fails the square check.')

    stack = [(1,2,5)]
    count = 0
    while stack:
        a,b,m = stack.pop()
        if m > 10**7:
            continue
        stack.extend([(a,m,3*a*m-b),(b,m,3*b*m-a)])
        for h,g in splits(m):
            assert set(norm_pairs(3*m,h)) == norm_pairs_by_residues(3*m,h)
            assert not (candidates(a,b,m,3*m,h) - {(a,b)})
            count += 1
    print(f'Two independent norm enumerations agree on {count} proper splits in the test tree.')
