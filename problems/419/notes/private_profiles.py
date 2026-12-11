"""Enumerate minimal hitting sets using future incidences on private edges."""

from itertools import combinations, product


def feasible(edges, inside, free):
    """Disjoint bitmasks inside and free specify a prefix."""
    unhit = [e for e in edges if not e & inside]
    if any(not e & free for e in unhit):
        return False
    private = [e for e in edges if (e & inside).bit_count() == 1]
    owners = [(e & inside) for e in private]
    columns = {}
    bits = free
    while bits:
        v = bits & -bits
        bits ^= v
        col = sum(1 << j for j, e in enumerate(private) if e & v)
        columns[col] = columns.get(col, 0) | v
    profiles = {0}
    for c in columns:
        profiles.update([p | c for p in profiles])
    for p in profiles:
        witnessed = 0
        for j, v in enumerate(owners):
            if not p >> j & 1:
                witnessed |= v
        if witnessed != inside:
            continue
        usable = 0
        for c, vs in columns.items():
            if c & ~p == 0:
                usable |= vs
        if all(e & usable for e in unhit):
            return True
    return False


def enumerate_minimal(edges, n):
    def visit(inside, free):
        if not feasible(edges, inside, free):
            return
        if not free:
            yield inside
            return
        v = free & -free
        yield from visit(inside, free ^ v)
        yield from visit(inside | v, free ^ v)

    yield from visit(0, (1 << n) - 1)


def brute(edges, n):
    return {
        s
        for s in range(1 << n)
        if all(s & e for e in edges)
        and all(any(s & e == 1 << i for e in edges) for i in range(n) if s >> i & 1)
    }


if __name__ == "__main__":
    # All antichains of edge subsets through four vertices, including the empty edge.
    count = prefix = 0
    for n in range(5):

        def families(k, seq):
            yield seq
            for e in range(k, 1 << n):
                if all(x & e not in (x, e) for x in seq):
                    yield from families(e + 1, seq + [e])

        for es in families(0, []):
            truth = brute(es, n)
            out = list(enumerate_minimal(es, n))
            assert len(out) == len(set(out)) and set(out) == truth
            count += 1
            for trits in product(range(3), repeat=n):
                a = sum(1 << i for i, t in enumerate(trits) if t == 1)
                f = sum(1 << i for i, t in enumerate(trits) if t == 2)
                assert feasible(es, a, f) == any(
                    a & s == a and not s & ~(a | f) for s in truth
                )
                prefix += 1
    for n in range(4, 10):
        s = 1 << n
        h = [s - 1 - (1 << i) for i in range(n)] + [
            s | (1 << i) | (1 << j) for i, j in combinations(range(n), 2)
        ]
        assert brute(h, n + 1) == set(h)
    print(
        count,
        "clutters;",
        prefix,
        "prefix checks; self-dual examples through 9 ordinary vertices",
    )
