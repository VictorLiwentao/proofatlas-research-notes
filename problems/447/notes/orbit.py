"""Certify one periodic orbit using exact rational reflections and crossing order."""
from fractions import Fraction as F

# The base is 0, the left side is 1 and the right side is 2.
WORD = '1010101010102020202020202101010101010120202020202020101010101012020202020202010101010102020202020202'


def plus(x,y):
    return (x[0]+y[0], x[1]+y[1])


def minus(x,y):
    return (x[0]-y[0], x[1]-y[1])


def scale(x,t):
    return (x[0]*t,x[1]*t)


def mul(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])


def conj(x):
    return (x[0],-x[1])


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]


def certify():
    zero,one,tip = (F(0),F(0)),(F(1),F(0)),(F(4,9),F(1,9))
    sides = [(zero,one),(zero,tip),(one,tip)]
    k,shift,rev = one,zero,False
    seams = []
    for letter in WORD:
        a,b = sides[int(letter)]
        transform = lambda z: plus(mul(k,conj(z) if rev else z),shift)
        seams.append((transform(a),transform(b),a,b))
        v = minus(b,a)
        j = scale(mul(v,v),1/dot(v,v))
        z = minus(a,mul(j,conj(a)))
        shift = transform(z)
        k = mul(k,conj(j) if rev else j)
        rev = not rev
    assert not rev and k == one and shift != zero
    D = shift
    bounds = [sorted((cross(D,a),cross(D,b))) for a,b,_,_ in seams]
    lo,hi = max(v[0] for v in bounds),min(v[1] for v in bounds)
    assert hi>lo
    c = (lo+hi)/2
    xs, points = [],[]
    for a,b,orig_a,orig_b in seams:
        s = (c-cross(D,a))/cross(D,minus(b,a))
        assert 0 < s < 1
        xs.append(dot(D,plus(a,scale(minus(b,a),s))))
        points.append(plus(orig_a,scale(minus(orig_b,orig_a),s)))
    assert all(x<y for x,y in zip(xs,xs[1:]))
    assert xs[-1]<xs[0]+dot(D,D)
    assert all(WORD[::2].count(i)==WORD[1::2].count(i) for i in '012')
    return points,c,hi-lo


if __name__ == '__main__':
    points,_,width = certify()
    print(f'All {len(points)} ordered crossings are strictly interior. Exact positive transverse gap verified.')
    print('Normalized drawing dimensions: base 1, altitude 1/9.')
