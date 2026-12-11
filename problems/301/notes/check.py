"""Check the one-vertex replication example by exact enumeration."""
from functools import lru_cache
from itertools import combinations, product


def packing(edges, capacity):
    @lru_cache(None)
    def best(w):
        answer = 0
        for edge in edges:
            if all(w[i] for i in edge):
                residual = tuple(k - (i in edge) for i, k in enumerate(w))
                answer = max(answer, 1 + best(residual))
        return answer
    return best(tuple(capacity))


def covering(edges, costs):
    return min(sum(k*b for k,b in zip(costs, bits))
               for bits in product(range(2), repeat=len(costs))
               if all(any(bits[i] for i in e) for e in edges))


def main():
    # 0 denotes v, 1..3 are a, and 4..6 are b.
    paths = {frozenset((a, 0, b)) for a in (1, 2, 3) for b in (4, 5, 6)}
    bypass = frozenset((1, 5))
    edges = {e for e in paths if not bypass <= e} | {bypass}
    for budget, target in ((0,1),(1,2),(2,3),(3,3)):
        w = (budget,) + (1,)*6
        assert packing(edges, w) == covering(edges, w) == target
    diagonal = [frozenset((i,0,i+3)) for i in (1,2,3)]
    pool = [bypass] + diagonal
    w = (2,) + (1,)*6
    assert packing(pool,w) == 2 and packing(edges,w) == 3
    for chosen in combinations(pool,3):
        assert any(sum(i in e for e in chosen)>w[i] for i in range(7))
    print('Vertex capacities 0, 1, 2, 3 give cover and packing values 1, 2, 3, 3.')
    print('At capacity 2, the specified two-packing pool attains 2; all paths attain 3.')


if __name__ == '__main__':
    main()
