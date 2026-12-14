"""Compare the packet count with triple Cauchy by coefficient extraction.
Standalone Python 3, no project imports. The test sees ordered partitions
in the fixed dimensions (2,2,3). Zeros are allowed in a partition.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement as multisets, product, permutations

dims=(2,2,3)
cells=list(product(*(range(k) for k in dims)))
def margins(t):
    return tuple(tuple(sum(a[i]==j for a in t) for j in range(k)) for i,k in enumerate(dims))
def dominant(m):
    return all(all(a>=b for a,b in zip(v,v[1:])) for v in m)
def shifts(k):
    for p in permutations(range(k)):
        yield (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:]),tuple(p[i]-i for i in range(k))
def cauchy(m,counts):
    # Multiply the character by each Vandermonde and extract coefficient
    # indexed by the highest weight plus rho. Each alternant contributes
    # exactly one strictly dominant monomial, of coefficient one.
    ans=0
    for (e,a),(f,b),(g,c) in product(*(shifts(k) for k in dims)):
        key=tuple(tuple(x+y for x,y in zip(v,s)) for v,s in zip(m,(a,b,c)))
        ans+=e*f*g*counts[key]
    return ans
def packet_count(boards,p):
    # The number of possible leaders equals nullity, in any total order.
    # Form the column of label counts for each board, including repetitions.
    pivots={}
    for board in boards:
        col=Counter()
        for j,a in enumerate(board):
            for i,x in enumerate(a):
                if x:
                    dest=a[:i]+(x-1,)+a[i+1:]
                    new=tuple(sorted(board[:j]+(dest,)+board[j+1:]))
                    col[i,x,new]+=1
        col=dict(col)
        while col:
            key=min(col)
            a=col[key]
            if key not in pivots:
                inv=pow(a,-1,p)
                pivots[key]={r:(v*inv)%p for r,v in col.items()}
                break
            for r,v in pivots[key].items():
                z=(col.get(r,0)-a*v)%p
                if z: col[r]=z
                else: col.pop(r,None)
    return len(boards)-len(pivots)
def run(n):
    counts=Counter()
    by=defaultdict(list)
    for t in multisets(cells,n):
        m=margins(t)
        counts[m]+=1
        if dominant(m): by[m].append(t)
    cases=0
    for m,b in by.items():
        ans=cauchy(m,counts)
        for p in (11,13):
            res=packet_count(b,p)
            assert res==ans,(m,p,res,ans)
            cases+=1
    print(f'n={n}, cells={dims}, multisets={sum(counts.values())}, partition triples={len(by)}, primes=11,13, agreements={cases}',flush=True)
if __name__=='__main__':
    for n in [7,8,9]:run(n)
