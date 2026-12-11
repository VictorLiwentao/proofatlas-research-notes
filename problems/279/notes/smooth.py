import math,sys
from functools import lru_cache
limit=int(sys.argv[1]);ps=list(map(int,sys.argv[2:]))
@lru_cache(None)
def tag(x):
 v=0
 for i,p in enumerate(ps):
  while x%p==0:x//=p;v^=1<<i
 return v if math.isqrt(x)**2==x else -1
edges={}
for m in range(2,math.isqrt(limit)+1):
 for n in range(1,m):
  z=m*m+n*n
  if z>limit: break
  if (m+n)%2==0 or math.gcd(m,n)!=1:continue
  x,y=m*m-n*n,2*m*n
  a,b,c=tag(x),tag(y),tag(z)
  if min(a,b,c)<0:continue
  i,j=sorted((a^c,b^c,(a^b)))[:2]
  if (i,j) not in edges or edges[i,j][2]>z:edges[i,j]=x,y,z
N=1<<len(ps);P=list(range(N))
par=[v.bit_count()%2 for v in P]
masks=[sum(1<<h for h in P if not(par[h&i]|par[h&j])) for i,j in edges]
full=(1<<N)-1
left=[full]*N
for block in masks:
 b=block
 while b:
  bit=b&-b;left[bit.bit_length()-1]&=~block;b^=bit
print('limit',limit,'primes',ps,'planes',len(edges),'uncovered ordered pairs of characters',sum(k.bit_count() for k in left))
