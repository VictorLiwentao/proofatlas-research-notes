"""Exact finite-field checks for the two edge models and the Fourier support test."""
from itertools import product


class Field:
    def __init__(self, degree, modulus):
        self.degree = degree
        self.q = 1 << degree
        self.elements = range(self.q)
        self.times = [[self.multiply(i, j, modulus) for j in self.elements] for i in self.elements]
        self.square = [self.times[x][x] for x in self.elements]
        self.inverse = [0] + [self.times[x].index(1) for x in range(1, self.q)]
        self.trace = []
        for x in self.elements:
            t, total = x, 0
            for _ in range(degree):
                total ^= t
                t = self.square[t]
            assert total in (0, 1)
            self.trace.append(total)

    def multiply(self, a, b, modulus):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= modulus
        return result

    def power(self, x, n):
        result = 1
        while n:
            if n & 1:
                result = self.times[result][x]
            x = self.square[x]
            n >>= 1
        return result


def check_upper_half(field):
    m, sq = field.times, field.square
    eta = field.trace.index(1)
    points = list(product(field.elements, range(1, field.q)))
    norm = [[sq[x] ^ m[x][y] ^ m[eta][sq[y]] for y in field.elements] for x in field.elements]
    for k in range(2, field.q):
        c = k ^ sq[k]
        for x, y in points:
            degree = 0
            for u, v in points:
                edge = norm[x ^ u][y ^ v] == m[c][sq[v]]
                renamed = u ^ m[k][v]
                upper = norm[x ^ renamed][y ^ v] == m[k][m[y][v]]
                assert edge == upper
                degree += int(edge)
            assert degree == field.q + 1


def rank_binary(values):
    pivots = {}
    for value in values:
        while value:
            b = value.bit_length()
            if b not in pivots:
                pivots[b] = value
                break
            value ^= pivots[b]
    return len(pivots)


def check_subfield_cosets(field):
    s = 1 << (field.degree // 2)
    subfield = [x for x in field.elements if field.power(x, s) == x]
    remaining = set(field.elements) - set(subfield)
    while remaining:
        u = next(iter(remaining))
        coset = {v ^ u for v in subfield}
        assert rank_binary(field.inverse[t] for t in coset) == field.degree
        remaining -= coset


def check_tits_support(field):
    # Standard Suzuki–Tits graph at q=8, sigma=4.
    m, sq = field.times, field.square
    points = list(product(field.elements, repeat=2))
    eta = field.trace.index(1)
    graph = {(x, y): field.power(x, 6) ^ m[x][y] ^ field.power(y, 4) for x, y in points}
    norm = {(x, y): sq[x] ^ m[x][y] ^ m[eta][sq[y]] for x, y in points}
    h = {p: graph[p] ^ norm[p] for p in points}
    for x, y in points:
        counts = [0]*field.q
        for u, v in points:
            val = graph[x, y] ^ graph[u, v] ^ m[x][v] ^ m[y][u]
            counts[val] += 1
        assert counts == [1] + [field.q + 1]*(field.q - 1)
    for t in range(1, field.q):
        for a, b in points:
            # Character of p given by the polar form of the norm at (a,b).
            coeff = sum((-1)**field.trace[m[t][h[x, y]] ^ m[a][y] ^ m[b][x]]
                        for x, y in points)
            if coeff:
                assert field.trace[m[norm[a,b]][field.inverse[t]]] == 0


if __name__ == "__main__":
    for degree, mod in ((2, 7), (3, 11), (4, 19), (6, 67), (8, 283)):
        field = Field(degree, mod)
        if degree <= 4:
            check_upper_half(field)
            print(f"q={field.q}: all edge relabelings and degrees verified")
        if degree == 3:
            check_tits_support(field)
            print("q=8: Suzuki–Tits incidence counts and all Fourier support implications verified")
        if degree % 2 == 0:
            check_subfield_cosets(field)
            print(f"q={field.q}: all nonzero quadratic-subfield cosets pass the reciprocal-span test")
