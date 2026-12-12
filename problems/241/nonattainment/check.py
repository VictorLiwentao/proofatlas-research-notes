"""Finite algebra checks for the nonattainment manuscript. Python 3.12."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def matrix_rank(rows):
    m = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(m[0])):
        k = next((i for i in range(r, len(m)) if m[i][j]), None)
        if k is None:
            continue
        m[k], m[r] = m[r], m[k]
        m[r] = [x / m[r][j] for x in m[r]]
        for i in range(r + 1, len(m)):
            m[i] = [x - m[i][j] * y for x, y in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            return r
    return r


def tensor_power(u, p):
    return tuple(prod(xs) for xs in product(u, repeat=p))


def check_normals():
    # Monomial coordinates suffice to check dependence of symmetric tensors.
    # Use unnormalized representatives. Scaling one per line preserves rank.
    lines = [(1, j) for j in range(-3, 4)] + [(0, 1)]
    cases = 0
    for u, v, w in combinations(lines, 3):
        assert matrix_rank([u,v,w]) == 2
        for p in range(2, 7):
            tensors = [[x**i*y**(p-i) for i in range(p+1)] for x,y in (u,v,w)]
            assert matrix_rank(tensors) == 3
            cases += 1
    print("Independent triples of tensor powers:", cases)
    # Test the adjoint rank obstruction on an actual block with grades 1,1,2.
    u, v, w = (1,0), (0,1), (3,4)
    basis = [(1,0,0), (0,1,0), (0,0,1)]
    normals = basis + [(1,1,0), (1,-1,0), (2,3,1), (0,2,-1)]

    def adj(x,a):
        return [a[0]*i for i in x] + [a[1]*i for i in x] + [
            a[2]*i for i in tensor_power(x,2)]

    total = 0
    for a,b in product(normals, repeat=2):
        rank = matrix_rank([adj(u,a), adj(v,b)] + [adj(w,e) for e in basis])
        assert (rank < 5) == (a[2] == b[2] == 0 and matrix_rank([a,b]) == 1)
        total += 1
    print("Submersion rank checks including parallel exceptions:", total)


def check_corners():
    # All transitions of two-sign states. Nonzero diagonals are included.
    labels = list(product((-1,1), repeat=2))
    flips = [(a,b) for a,b in product(labels,repeat=2) if a != b]
    cases = 0
    for x,y in product(range(-2,3), repeat=2):
        def score(u,v):
            return (7*u[0]*u[1] - 5*v[0]*v[1] + 3*u[0] + 4*v[1]
                    + x*u[0]*v[1] + y*v[0]*u[1])
        for (a,b),(c,d) in product(flips,repeat=2):
            lhs = score(b,d) - score(a,d) - score(b,c) + score(a,c)
            rhs = x*(b[0]-a[0])*(d[1]-c[1])+y*(b[1]-a[1])*(d[0]-c[0])
            assert lhs == rhs
            cases += 1
    print("Mixed differences for ordered jump pairs:", cases)


def check_dilation():
    support = [Q(1,9), Q(3,8), Q(1,2), Q(7,8)]
    cases = 0
    for k in range(1,5):
        for rhos in combinations(support,k):
            for u in (Q(1,4),Q(1),Q(4)):
                for jumps in [[0],[-1,0,1],[-5,-1,0,1,5]]:
                    top = max(jumps)
                    # Exact squared distances. Distinctness at the far end
                    # suffices even when some of the interior distances tie.
                    dist = {(r,z): (z-r*u)**2/(1-r*r)
                            for r,z in product(rhos,jumps)}
                    assert [p for p,d in dist.items() if d == max(dist.values())] == [
                        (max(rhos),-top)]
                    cases += 1
    print("Unique extreme squared distances:", cases)


def check_coplanar_example():
    # CHSH directions e1,e2,e1+e2,e1-e2. The four line arrangements have
    # eight open sectors. A hyperplane sign pair has constant score in all.
    samples = [(a,b) for a,b in product((-2,-1,1,2),repeat=2) if abs(a)!=abs(b)]
    sign = lambda x: 1 if x>0 else -1
    for a,b in samples:
        u,v,x,y = map(sign,(a,b,a+b,a-b))
        assert u*x+u*y+v*x-v*y == 2
    print("Coplanar hyperplane example, sectors:", len(samples))


if __name__ == '__main__':
    check_normals()
    check_corners()
    check_dilation()
    check_coplanar_example()
    print("All finite checks passed. These tests do not verify the general proof.")
