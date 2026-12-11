"""Exact reachability for successive left/right fan blocks in one obtuse triangle."""
from fractions import Fraction as F
from itertools import product


def linear(a, ka, b, kb):
    return tuple(ka*x+kb*y for x,y in zip(a,b))


def minus(a,b):
    return linear(a,1,b,-1)


def clip(poly,form):
    # Use CLOSED half-planes, so even boundary-only contact is retained.
    def value(v):
        return form[0]+v[0]*form[1]+v[1]*form[2]
    if not poly:
        return []
    out = []
    v = poly[-1]
    f = value(v)
    for w in poly:
        g = value(w)
        if f*g < 0:
            ratio = f/(f-g)
            out.append(tuple(a+ratio*(b-a) for a,b in zip(v,w)))
        if g >= 0:
            out.append(w)
        v,f = w,g
    return list(dict.fromkeys(out))


def rotations(slope,limit):
    c = (1-slope**2)/(1+slope**2)
    s = 2*slope/(1+slope**2)
    x,y = F(1),F(0)
    for j in range(1,limit+1):
        x,y = c*x-s*y,s*x+c*y
        yield j,x,y


def check():
    L,R = F(1,4), F(1,5)
    a = R/(L+R)
    h = a*L
    poly = [(F(0),F(0)), (L,F(0)), (-R,R)]
    levels = [((),poly,(1,0,0),(0,1,0),(0,0,1))]
    for step in (1,2):
        nxt = []
        for word,P,c,s,y in levels:
            for (p,cu,su),(q,cv,sv) in product(rotations(L,6),rotations(R,8)):
                cw = linear(c,cu,s,su)
                sw = linear(c,su,s,-cu)
                cn = linear(cw,cv,sw,sv)
                sn = linear(sw,cv,cw,-sv)
                yn = minus(minus(sw,sn),y)
                tests = [
                    minus(sw,y),
                    minus(y,linear(sw,a,cw,h)),
                    minus(linear(sw,a,cw,-h),y),
                    cn, yn, linear(yn,1,sn,1),
                    minus(linear(cn,h,sn,-a),yn)
                ]
                possible = P
                for test in tests:
                    possible = clip(possible,test)
                    if not possible:
                        break
                if possible:
                    nxt.append((word+((p,q),),possible,cn,sn,yn))
        levels = nxt
        print(f'{step} block(s), closed feasible sequences:', [r[0] for r in levels])
    assert not levels


if __name__ == '__main__':
    check()
