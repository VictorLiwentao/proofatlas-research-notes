"""Compute six-matching signatures and verify closure under three five-port joins."""

from collections import Counter
from check_caps import all_caps
from functools import lru_cache
from itertools import combinations, permutations
from verify import STATES, IDS, key

X, Y = 7653108478095833, 64404485559832102


def petersen():
    return (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
    )


def flower(k):
    edges = [(4 * i, 4 * i + j) for i in range(k) for j in (1, 2, 3)]
    for i in range(k):
        for j in (1, 2, 3):
            t = 5 - j if i == k - 1 and j != 1 else j
            edges.append((4 * i + j, 4 * ((i + 1) % k) + t))
    return edges


def spectrum(internal, ports):
    """All boundary states extendible by six matchings of the actual piece."""
    verts = sorted(set(ports) | {v for edge in internal for v in edge})
    bit = {v: 1 << i for i, v in enumerate(verts)}
    adj = {v: [] for v in verts}
    for j, (a, b) in enumerate(internal):
        adj[a].append((b, 1 << j))
        adj[b].append((a, 1 << j))

    @lru_cache(None)
    def match(free):
        if not free:
            return (0,)
        v = verts[(free & -free).bit_length() - 1]
        return tuple(
            e | m
            for w, e in adj[v]
            if free & bit[w]
            for m in match(free ^ bit[v] ^ bit[w])
        )

    @lru_cache(None)
    def choices(ends):
        taken = [bit[v] for j, v in enumerate(ports) if ends >> j & 1]
        if len(set(taken)) != len(taken):
            return ()
        return match((1 << len(verts)) - 1 - sum(taken))

    allbits = (1 << len(internal)) - 1

    def ok(s):
        groups = sorted((choices(c) for c in key(s)), key=len)

        def extend(i, seen, twice):
            if i == 6:
                return twice == allbits
            for m in groups[i]:
                if twice & m:
                    continue
                next_twice = twice | (seen & m)
                next_seen = seen | m
                if i == 4 and next_seen != allbits:
                    continue
                if extend(i + 1, next_seen, next_twice):
                    return True
            return False

        return extend(0, 0, 0)

    return sum(1 << i for i, s in enumerate(STATES[5]) if ok(s))


def pieces(edges, center):
    nei = [v if u == center else u for u, v in edges if center in (u, v)]
    for a, b in combinations(nei, 2):
        deleted = {a, b, center}
        rest = []
        ports = []
        for u, v in edges:
            if u not in deleted and v not in deleted:
                rest.append((u, v))
            elif (u in deleted) != (v in deleted):
                ports.append(v if u in deleted else u)
        if len(ports) == 5:
            yield rest, ports


S = STATES[5]
perms = list(permutations(range(5)))
pm = [[IDS[5][key([s[j] for j in p])] for s in S] for p in perms]


@lru_cache(None)
def bits(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)


@lru_cache(None)
def orbit(x):
    return frozenset(sum(1 << p[i] for i in bits(x)) for p in pm)


def reduce(ms):
    bounds = []
    for x in sorted(set(ms), key=lambda m: (m.bit_count(), m)):
        if not any(b & x == b for b in bounds):
            bounds.append(x)
    return bounds


def transfer(x, y, z):
    # x parallel joins between pieces, y left-to-apex, z right-to-apex
    lut = {}
    for j, s in enumerate(S):
        for p in permutations(range(6)):
            t = tuple(sum(1 << p[c] for c in range(6) if a >> c & 1) for a in s)
            lut.setdefault(t[:x], set()).add((j, t[x : x + z], t[x + z :]))
    tab = [[0] * 56 for s in S]
    for i, s in enumerate(S):
        for j, to_k, free in lut[s[:x]]:
            apex = s[x : x + y] + to_k
            used = 0
            for a in apex:
                if used & a:
                    break
                used |= a
            else:
                out = s[x + y :] + free + ((63 ^ used,) if len(apex) == 2 else ())
                tab[i][j] |= 1 << IDS[5][key(out)]

    @lru_cache(None)
    def row(i, b):
        v = 0
        for j in bits(b):
            v |= tab[i][j]
        return v

    def combine(a, b):
        v = 0
        for i in bits(a):
            v |= row(i, b)
        return v

    return combine


def run():
    """Close signature lower bounds under joins, retaining an inclusion antichain."""
    caps = all_caps()
    seeds = {m for m in caps if m.bit_count() == 16}
    for edges, centers in [(petersen(), range(10)), (flower(5), range(20))]:
        for center in centers:
            for rest, ps in pieces(edges, center):
                seeds.update(orbit(spectrum(rest, ps)))
    operations = [transfer(*g) for g in [(2, 1, 1), (2, 2, 0), (1, 2, 1)]]
    while True:
        base = reduce(seeds)
        print(len(base), Counter(b.bit_count() for b in base), flush=True)
        images = {op(a, b) for op in operations for a in base for b in base}
        bad = [x for x in images if not any(x & b == b for b in base)]
        if not bad:
            break
        for x in reduce(bad):
            seeds.update(orbit(x))
    print("minimum intersection", min((a & b).bit_count() for a in base for b in base))
    return base


def explicit_join(x, y, z):
    # Cross-check the transfer against direct matching enumeration on two pentagons.
    edges = [(off + i, off + (i + 1) % 5) for off in (0, 5) for i in range(5)]
    edges += [(j, 5 + j) for j in range(x)]
    edges += [(x + j, 10) for j in range(y)] + [(5 + x + j, 10) for j in range(z)]
    ports = (
        list(range(x + y, 5))
        + list(range(5 + x + z, 10))
        + ([10] if y + z == 2 else [])
    )
    return spectrum(edges, ports)


def check_partition():
    red = {(0, 3), (0, 4), (1, 2), (1, 4), (2, 3)}
    built = 1  # all five ports in one matching
    for i, state in enumerate(S[1:], 1):
        rare = [
            tuple(j for j in range(5) if not (c >> j & 1))
            for c in key(state)
            if c.bit_count() == 3
        ]
        assert len(rare) == 2
        if (rare[0] in red) != (rare[1] in red):
            built |= 1 << i
    assert built == X and X ^ Y == (1 << 56) - 1
    cycle = spectrum([(i, (i + 1) % 5) for i in range(5)], list(range(5)))
    for shape in [(2, 1, 1), (1, 2, 1), (2, 2, 0)]:
        assert transfer(*shape)(cycle, cycle) == explicit_join(*shape)
    return cycle


if __name__ == "__main__":
    cycle = check_partition()
    assert orbit(cycle) == {m for m in all_caps() if m.bit_count() == 16}
    bounds = run()
    assert len(bounds) == 377
    assert min((a & b).bit_count() for a in bounds for b in bounds) == 1
    assert all(a & ~m for a in bounds for m in (X, Y))
    print(
        "Partition, direct matching checks, closure, and all pairwise intersections verified."
    )
