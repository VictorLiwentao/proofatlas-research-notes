import math,itertools,sys
from functools import lru_cache
from collections import defaultdict,deque
limit=int(sys.argv[1])
spf=list(range(limit+1))
for l in range(2,math.isqrt(limit)+1):
 if spf[l]==l:
  for k in range(l*l,limit+1,l):
   if spf[k]==k:spf[k]=l
@lru_cache(None)
def sf(k):
 if k<2:return 1
 p=spf[k];v=sf(k//p);return v//p if v%p==0 else v*p
def add(a,b):return a*b//math.gcd(a,b)**2
edges=[]
for m in range(2,math.isqrt(limit)+1):
 for n in range(1,m):
  z=m*m+n*n
  if z>limit:break
  if (n+m)%2==0 or math.gcd(n,m)>1:continue
  x,y=m*m-n*n,2*m*n;a,b,c=map(sf,(x,y,z))
  edge=tuple(sorted((add(a,b),add(b,c),add(c,a))))
  edges.append((z,x,y,edge))
parent={};net=defaultdict(list)
def root(x):
 while x!=parent.setdefault(x,x):
  parent[x]=parent[parent[x]];x=parent[x]
 return x
for z,x,y,edge in sorted(edges):
 for h in edge[1:]:parent[root(h)]=root(edge[0])
 for a,b in itertools.combinations(edge,2):net[a].append((b,(x,y,z)));net[b].append((a,(x,y,z)))
groups=defaultdict(list)
for h in parent:groups[root(h)].append(h)
for xs in sorted(groups.values(),key=len,reverse=True)[:4]:print(len(xs),sorted(xs)[:70])
for xs in sorted(groups.values(),key=len,reverse=True):
 pool=set(xs); starts=sorted(pool)[:1000]
 for i,a in enumerate(starts):
  for b in starts[i+1:]:
   ab=add(a,b)
   if ab not in pool: continue
   for c in starts:
    if c in [a,b,ab]:continue
    points=[a,b,ab,c,add(a,c),add(b,c),add(ab,c)]
    if all(h in pool for h in points):
     print('basis',a,b,c,'points',points)
     q=deque([a]);seen={a:None}
     while q and not all(t in seen for t in points):
      t=q.popleft()
      for h,tri in net[t]:
       if h not in seen: seen[h]=t,tri;q.append(h)
     used=set()
     for t in points:
      while t!=a:t,tri=seen[t];used.add(tri)
     print(sorted(used,key=lambda t:t[2]));quit()
print('none')
