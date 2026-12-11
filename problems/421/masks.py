from itertools import permutations, product
from collections import Counter,defaultdict
from functools import lru_cache
n=4
e=tuple(range(1,n+1))
def mul(x,s):
 z=list(x);z[s],z[s+1]=z[s+1],z[s];return tuple(z)
def length(x):return sum(i>j for a,i in enumerate(x) for j in x[a+1:])
def reduced(w):
 if w==e:return ()
 s=next(i for i in range(n-1) if w[i]>w[i+1]);return reduced(mul(w,s))+(s,)
@lru_cache(None)
def kl(w):
 if w==e:return {(e,0):1}
 s=reduced(w)[-1];v=mul(w,s);o=Counter()
 for (x,j),c in kl(v).items():
  xs=mul(x,s);o[xs,j]+=c;o[x,j+(1 if x[s]<x[s+1] else -1)]+=c
 for x in permutations(e):
  if x[s]>x[s+1] and (m:=kl(v).get((x,1),0)):
   for (y,j),c in kl(x).items():o[y,j]-=m*c
 return {k:v for k,v in o.items() if v}
for w in sorted(permutations(e),key=length):
 word=reduced(w);masks=defaultdict(list)
 for bits in product([0,1],repeat=len(word)):
  x=e;f=0
  for s,active in zip(word,bits):
   if active:x=mul(x,s)
   else:f+=1 if x[s]<x[s+1] else -1
  masks[x,f].append(bits)
 for (x,f),L in masks.items():
  if f<length(w)-length(x) and 0<kl(w).get((x,f),0)<len(L):
   print(w,tuple(i+1 for i in word),x,f,L,[(j,c) for (y,j),c in kl(w).items() if y==x]);raise SystemExit
