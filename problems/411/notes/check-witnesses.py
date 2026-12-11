"""Independently validate CSV witnesses from unknown-agent.cpp using permutations."""
import csv
from itertools import permutations
from pathlib import Path
import sys

profiles = set()
checked = 0
for path in map(Path, sys.argv[1:]):
    for r in csv.DictReader(path.open()):
        if not r["witness"]:
            raise ValueError(f"no direct witness in {path}, trial {r['trial']}")
        bundles = list(map(int, r["witness"].split()))
        weights = list(map(int, r["weights"].split()))
        n = len(bundles)
        m, rem = divmod(len(weights), n-1)
        assert rem == 0 and all(v >= 0 for v in weights)
        assert all(0 <= b < 1 << m for b in bundles)
        expanded = [[g for g in range(m) if b & (1 << g)] for b in bundles]
        assert sorted(g for b in expanded for g in b) == list(range(m))
        acceptable = []
        for i in range(n-1):
            w = weights[m*i:m*(i+1)]
            values = [sum(w[g] for g in b) for b in expanded]
            # Test each possible removal explicitly. Empty targets have no test.
            acceptable.append([all(v >= values[j]-w[g] for j,b in enumerate(expanded)
                                   for g in b) for v in values])
        for free in range(n):
            others = [j for j in range(n) if j != free]
            assert any(all(acceptable[i][j] for i,j in enumerate(p))
                       for p in permutations(others)), (path,r["trial"],free)
        profiles.add((n,m,tuple(weights)))
        checked += 1
print(f"Verified {checked} partitions covering {len(profiles)} distinct known-agent profiles.")
