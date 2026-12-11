"""Control instance from arXiv:2604.18216v4, Eqs. (2)-(3)."""
from itertools import product, permutations, combinations

types = "AABBCCxy"
def values(t):
    u, v = sorted(set("ABC")-{t})
    def value(s):
        gs = [types[g] for g in range(8) if s & (1 << g)]
        if not gs:
            return 0
        if set((u,v,"x")).issubset(gs):
            return 7
        scores = [1]
        for a,b in combinations(gs,2):
            pair={a,b}
            ranks=[({t,"y"},6),({u,v},5),({t,"x"},4),({u,"y"},3),
                   ({v,"y"},3),({t,u},2),({t,v},2)]
            scores.extend(k for p,k in ranks if pair==p)
        return max(scores)
    return [value(s) for s in range(256)]

def trims(bundle):
    return [bundle ^ (1 << g) for g in range(8) if bundle & (1 << g)]

def accepts(row,p,b):
    return all(row[b]>=row[s] for target in p for s in trims(target))

rows=[values(t) for t in "ABC"]
parts=set()
for owners in product(range(3),repeat=8):
    p=tuple(sum(1<<g for g,owner in enumerate(owners) if owner==i) for i in range(3))
    assert not all(accepts(row,p,b) for row,b in zip(rows,p))
    parts.add(tuple(sorted(p)))
live={}
for p in sorted(parts):
    holes={b for a,c,b in permutations(p) if accepts(rows[0],p,a) and accepts(rows[1],p,c)}
    if holes: live[p]=holes
valid=live.copy()
removed=[]
while live:
    holes=set.union(*live.values())
    covered={s for s in range(256) if any(s & ~b == 0 for b in holes)}
    bad={}
    for p in live:
        outside=[s for b in p for s in trims(b) if s not in covered]
        if outside: bad[p]=min(outside)
    if not bad: break
    removed.append(bad)
    live={p:h for p,h in live.items() if p not in bad}
assert not live
synth=[max([0]+[len(removed)-i for i,bad in enumerate(removed)
                  if any(t & ~s == 0 for t in bad.values())]) for s in range(256)]
assert synth[0]==0
assert not any(accepts(synth,p,b) for p,hs in valid.items() for b in hs)
print("Partitions:",len(parts),"viable:",len(valid),"removed per round:",[len(b) for b in removed])
print("Original and constructed last valuations both exclude all complete allocations.")
