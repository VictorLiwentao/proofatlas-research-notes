"""Cross-check the path-end bounds against Hamilton cycles on small assembled graphs."""
from itertools import combinations, product


def clique(edges, chosen):
    edges.update(combinations(sorted(chosen), 2))


def build(n, edges, marks, m, a):
    out = {(i+mcopy*n, j+mcopy*n) for i, j in edges for mcopy in range(m)}
    clique(out, [i+q*n for q in range(m) for i in marks])
    N = n*m+a
    for j in range(n*m, N):
        out.update((i, j) for i in range(j))
    adj = [0] * N
    for x, y in out:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return adj


def hamilton(adj):
    # A path always starts at vertex zero. One bit per possible last vertex.
    N = len(adj)
    last = [0] * (1 << N)
    last[1] = 1
    for mask in range(3, 1 << N, 2):
        remaining = mask ^ 1
        while remaining:
            one = remaining & -remaining
            remaining ^= one
            v = one.bit_length() - 1
            if last[mask ^ one] & adj[v]:
                last[mask] |= one
    return bool(last[-1] & adj[0])


def deficit(n, edges, marks):
    best = 2*n
    for chosen in product((False, True), repeat=len(edges)):
        parent = list(range(n))
        degree = [0] * n
        def root(v):
            while v != parent[v]:
                v = parent[v]
            return v
        for (x, y), take in zip(edges, chosen):
            if not take:
                continue
            degree[x] += 1
            degree[y] += 1
            u, v = root(x), root(y)
            if u == v or degree[x] > 2 or degree[y] > 2:
                break
            parent[u] = v
        else:
            best = min(best, sum(2-degree[i] for i in range(n) if i not in marks))
    return best


if __name__ == '__main__':
    count = 0
    for n in (3, 4):
        vertices = list(range(n))
        possible = list(combinations(vertices, 2))
        for sel in product((False, True), repeat=len(possible)):
            edges = [e for e, yes in zip(possible, sel) if yes]
            reached = {0}
            for _ in vertices:
                for x, y in edges:
                    if x in reached or y in reached:
                        reached.update((x, y))
            if len(reached) < n:
                continue
            for size in range(2, n+1):
                for marks in combinations(vertices, size):
                    b = deficit(n, edges, marks)
                    m = 2
                    upper = m*b//2+1
                    assert hamilton(build(n, edges, marks, m, upper))
                    count += 1
                    if b:
                        assert not hamilton(build(n, edges, marks, m, (m*b-1)//2))
                        count += 1
    print(f'Checked {count} Hamiltonicity predictions on two-copy assemblies.')
