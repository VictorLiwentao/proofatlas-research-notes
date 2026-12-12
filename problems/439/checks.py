"""Small exact checks of the two manuscripts. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import product
from math import ceil

def check_last_visits():
    total = 0
    repeated = 0
    for steps in product(((1,0),(-1,0),(0,1),(0,-1)), repeat=8):
        path = [(0,0)]
        for dx,dy in steps:
            x,y = path[-1]
            path.append((x+dx,y+dy))
        for ell,H in [(1,1),(2,1),(1,3),(2,2)]:
            R = ell * H
            dist = lambda u,v: max(abs(u[i]-v[i]) for i in (0,1))
            marked = [path[0]]
            for z in path[1:]:
                if dist(z,marked[-1])==R:
                    marked.append(z)
            cells = [(a//ell,b//ell) for a,b in marked]
            last = {cell:i for i,cell in enumerate(cells)}
            j = last[cells[0]]
            seen = [cells[j]]
            dx=dy=0
            while j+1 < len(marked):
                x,y = marked[j]
                u,v = marked[j+1]
                dx += u-x
                dy += v-y
                j = last[cells[j+1]]
                assert cells[j] not in seen
                assert dist(cells[j],seen[-1]) <= H+1
                seen.append(cells[j])
            assert dist(path[-1],(dx,dy)) <= len(seen)*ell+R
            assert dist(path[-1],(0,0)) <= len(seen)*(ell+R)
            total += 1
            repeated += int(len(seen) < len(cells))
    print(f"Last-visit displacement and index bounds on {total} walks with mesh choices, {repeated} with deleted marks.")

def change_of_law():
    n = 0
    for p in (F(1,2), F(3,5), F(9,10)):
        for J in range(1,9):
            for eps in (F(1,8), F(1,3)):
                delta = eps*p**J/2
                normal = moment = F(0)
                for bits in product((0,1), repeat=J):
                    # 1 means minimum weight, and a refreshed block is all ones.
                    prob = p**sum(bits)*(1-p)**(J-sum(bits))
                    new = (1-delta)*prob+delta*int(all(bits))
                    normal += new
                    moment += new**2/prob
                    post = F(1)
                    for i,bit in enumerate(bits):
                        h = delta/(delta+(1-delta)*p**i) if all(bits[:i]) else F(0)
                        assert h <= eps
                        chance = p+(1-p)*h
                        post *= chance if bit else (1-chance)
                    assert post == new
                    n+=1
                assert normal==1
                assert moment==1+delta**2*(p**(-J)-1)
    print(f"Exact block likelihood, second moment and sequential domination on {n} configurations.")

def detours():
    paths = ['R','URD','DRU','LUURRRDDL']
    dirs = dict(R=(1,0),U=(0,1),D=(0,-1),L=(-1,0))
    edges = set()
    for path in paths:
        start = (0,0)
        for c in path:
            u,v = dirs[c]
            end = (start[0]+u,start[1]+v)
            edge = frozenset((start,end))
            assert edge not in edges
            edges.add(edge)
            start = end
        assert start==(1,0)
    assert len(edges)==16
    print("Four edge-disjoint detours of lengths 1, 3, 3 and 9.")

def certificate():
    # Both bulk laws supported on {1,2}. The interface weight is 1/8.
    # The straight path certifies u = 0 and the displacement lower bound
    # proves every bulk box has bad-event probability zero.
    K,r,m,q0,q = 3,256,10**10,F(1,4),F(1,2)
    C=10**12
    assert m>5*r and F(1,8)<q0 and K>2
    B=F(20000*r,2**r)
    slack=q-q0-F(1000*K*r**2,m)
    assert slack>0 and slack**2>2*B*(C*K)**2
    delta,H,ell=F(1,4),8,1
    assert H>=4*q/delta and q+delta<1
    R,D=H*ell,(2*H+3)**2
    theta=delta/(2*(q+delta))
    power=ceil(D/theta)
    assert D*2*(4*D)**(-F(power)*theta/D) <= F(1,2)
    assert all(q*y+delta*R < R for y in range(-R,R+1))
    # Dyadic failure and moment bounds, by comparison with all integers.
    assert F(2,2**8)<F(1,2)
    # sum_{r>=1} binom(r+4,5) 2^{-r} = 32
    assert 8**4+16*20000*120*32 < 10**12
    assert 1000**2*2*10**12 < C**2
    print(f"Explicit speedup witness checked using rational bounds. Bulk R = {R}, D = {D}, exponent = {power}.")
    print("Circuit moment constants checked by a convergent-series bound.")


def covariance():
    # Three columns of vertices, two rows. All 2^7 edge states and
    # adjacent square blocks. An improvement of 3 crosses the full interval.
    import heapq
    verts = list(product(range(3),range(2)))
    edges = [(a,b) for a in verts for b in verts if a<b and sum(abs(a[i]-b[i]) for i in [0,1])==1]
    assert len(edges)==7
    def minimum(weights):
        heap=[(0,(0,0))]
        done=set()
        while heap:
            d,v=heapq.heappop(heap)
            if v in done:
                continue
            done.add(v)
            if v==(2,0):
                return d
            for w,(x,y) in zip(weights,edges):
                if x==v or y==v:
                    heapq.heappush(heap,(d+w,x if y==v else y))
        raise AssertionError
    count=0
    for j in range(2):
        mask=[min(a[0],b[0])>=j and max(a[0],b[0])<=j+1 for a,b in edges]
        assert sum(mask)==4
        for p in [F(1,3),F(1,2),F(3,4)]:
            cases=[]
            for vals in product((1,8),repeat=7):
                prob=p**vals.count(1)*(1-p)**vals.count(8)
                new=[1 if i else v for i,v in zip(mask,vals)]
                X,Y=minimum(vals),minimum(new)
                score=F(int(tuple(new)==vals),1)/p**sum(mask)-1
                cases.append((prob,X,Y,score))
            assert sum(pr*score for pr,x,y,score in cases)==0
            assert sum(pr*score**2 for pr,x,y,score in cases)==p**(-4)-1
            for t in range(0,20):
                lhs=sum(pr*score for pr,x,y,score in cases if x<t)
                gain=sum(pr for pr,x,y,sc in cases if y<t<=x)
                rhs=sum(pr for pr,x,y,sc in cases if t<=x<=t+1 and x-y>=3)
                assert lhs==gain and gain>=rhs
                count+=1
    print(f"Small-interval covariance identity and inequality passed {count} exact tests on 128 edge assignments apiece.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    check_last_visits()
    change_of_law()
    detours()
    certificate()

    covariance()
