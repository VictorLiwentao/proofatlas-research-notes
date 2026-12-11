"""Compare the fan criterion with geometrically independent reflection unfolding."""
from itertools import product
from math import cos, pi, sin
from random import Random


def one_fan(A, B, p, q):
    u, v = p*A, q*B
    if not (0 < u < pi/2 and 0 < v < pi/2):
        return False
    return (sin(u)*sin(v) + cos(u)*cos(v) >
            cos(A)/sin(A)*sin(u)*cos(v) + cos(B)/sin(B)*cos(u)*sin(v))


def state_test(A,B,blocks):
    assert len(blocks)%2 == 1
    left, right = sin(B)/sin(A+B), sin(A)/sin(A+B)
    turns = [2*(p*A-q*B) for p,q in blocks]
    t = sum((-1)**i * angle for i,angle in enumerate(turns)) / 2
    states = []
    for (p,q), turn in zip(blocks,turns):
        w = 2*p*A-t
        shift = 2*sin(q*B)*cos(w-q*B)
        states.append((t,w,shift))
        t = turn-t
    y = sum((-1)**i*shift for i,(_,_,shift) in enumerate(states)) / 2
    for (p,q), (t,w,shift) in zip(blocks,states):
        if not (-B < t < A and max(0,-sin(t)) < y < left*sin(A-t)
                and 0 < w < pi and 0 < y < sin(w)
                and y < left*sin(w-A) and sin(w)-y < right*sin(w-B)):
            return False
        y = shift-y
    return True


def unfold(A,B,blocks):
    word = []
    for p,q in blocks:
        word += [1,0]*p + [2,0]*(q-1) + [2]
    tip = sin(B)/sin(A+B)*complex(cos(A),sin(A))
    sides = [(0j,1+0j),(0j,tip),(1+0j,tip)]
    mirrors = []
    for a,b in sides:
        k = (b-a)/(b-a).conjugate()
        mirrors.append((k,a-k*a.conjugate()))
    k, shift, rev = 1+0j, 0j, False
    seams = []
    # Doubling an odd word gives a translation, and its allowed offsets
    # form an interval symmetric about the one-word glide axis.
    for side in word*2:
        a,b = sides[side]
        seams.append(tuple(k*(z.conjugate() if rev else z)+shift for z in (a,b)))
        j,c = mirrors[side]
        shift += k*(c.conjugate() if rev else c)
        k *= j.conjugate() if rev else j
        rev = not rev
    if abs(shift) < 1e-9:
        return False
    direction = shift.conjugate()/abs(shift)
    seams = [(a*direction,b*direction) for a,b in seams]
    lo = max(min(a.imag,b.imag) for a,b in seams)
    hi = min(max(a.imag,b.imag) for a,b in seams)
    if hi-lo < 1e-9:
        return False
    y = (hi+lo)/2
    xs = [a.real+(b.real-a.real)*(y-a.imag)/(b.imag-a.imag) for a,b in seams]
    return all(x < z for x,z in zip(xs,xs[1:])) and xs[-1] < xs[0]+abs(shift)


if __name__ == '__main__':
    rng = Random(447)
    samples = hits = triples = triple_hits = 0
    for _ in range(3000):
        A,B = [rng.uniform(4,43)*pi/180 for _ in range(2)]
        p,q = int(pi/(2*A)),int(pi/(2*B))
        trial = [(max(1,p+rng.choice([-1,0,0,1])),max(1,q+rng.choice([-1,0,0,1])))]
        observed = unfold(A,B,trial)
        assert observed == one_fan(A,B,*trial[0]) == state_test(A,B,trial)
        samples += 1
        hits += observed
        trial = trial*3
        if rng.randrange(2):
            j = rng.randrange(3)
            trial[j] = (max(1,trial[j][0]+rng.choice([-1,1])),trial[j][1])
        observed = unfold(A,B,trial)
        assert observed == state_test(A,B,trial), (A,B,trial)
        triples += 1
        triple_hits += observed
    print(f'One-block comparisons: {samples}, positive {hits}')
    print(f'Three-block comparisons: {triples}, positive {triple_hits}')
