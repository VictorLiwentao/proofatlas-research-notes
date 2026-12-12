"""Reproduce the finite checks in verification.md using Python 3.10+."""
from fractions import Fraction as F
from itertools import product, combinations
from formula import Grid, level, evaluate, ceil_cuberoot, moments, witness


def integral(polynomial):
    # Input is a map from exponents to coefficients on the unit interval.
    return sum(F(c, j+1) for j,c in polynomial.items())


def ball_checks():
    # Unit parent radius. Verify the weighting and value at the origin.
    assert integral({3:12,5:-12}) == 1
    assert integral({2:18,4:-18}) == F(12,5)
    # Multiply both densities by pi. Compare the uniform-ball mixture
    # with two overlapping caps for a range of rational distances.
    for j in range(101):
        x = F(j,100)
        mixture = 9 * ((1-x)-(1-x**3)/3)
        cap_height = (1-x)/2
        cap_volume_over_pi = cap_height**2 * (F(1,2) - cap_height/3)
        convolution = 2 * cap_volume_over_pi * 36
        assert mixture == convolution
        if j:
            overlap = convolution/6
            assert (1-overlap)/x == F(3,2) - x**2/2
    print("Ball mixture and Newton potential: 101 rational distances, self term 12/5")


def uniform_constants():
    # All estimates here are at the worst t=2 after extracting decreasing
    # powers. The inequalities use pi < 22/7.
    pi = F(22,7)
    # On [1,2], 27/16 - y**3*(2-y) factors into two nonnegative terms.
    # Coefficients are listed in order of increasing powers.
    linear_sq = [F(9,4), -3, 1]       # (y-3/2)**2
    positive = [F(3,4), 1, 1]        # y**2 + y + 3/4
    coeff = [F(0)]*5
    for i,a in enumerate(linear_sq):
        for j,b in enumerate(positive):
            coeff[i+j] += a*b
    assert coeff == [F(27,16), 0, 0, -2, 1]
    assert F(5,3)*(1-pi/12) > F(6,5)
    assert F(5,3)*3 == 5
    print("Budget drop: factored the quartic exactly. Node coefficient > 6/5")

    assert pi*(2 + F(5,32*2**9)) < 9
    assert F(30,32) < 1
    assert F(8,16)+F(8,2**5) < 1
    assert 5 + 1 + 3 + 1 + F(1,2) + 1 < 12
    for n in range(1,25):
        t = 2**n
        g = level(n)
        M = t**3
        assert g.ell*g.h == t**7 and g.d == 32**3*t**54
        assert g.K == 3*M and g.Q == 3*t**9*(g.d+1)
        assert g.Q >= t**9
        assert M*M/(g.h*g.ell) == F(1,t)
        assert 10*g.h*g.K*M/g.s**2 == F(30,32*t)
        assert F(M*g.K*(g.d+1),1)/(2*g.s*g.Q) == F(1,2*t)
        assert g.p == 16*t*g.K*g.Q*(54*n+16)
        # Real-scale sparse arrays, including a collision and empty slots.
        assert evaluate(g, [])[2] == 0
        one = evaluate(g, [(g.Q,(1,))])[2]
        rare = evaluate(g, [(1,(1,))])[2]
        assert one == g.h/(2*(3*g.h+2*g.s)) and 0 < rare < one
        assert evaluate(g,[(g.Q,(1,1))])[2] == 0
        ends = evaluate(g, [(g.Q,(1,g.d))])[2]
        assert 0 < ends < 8
        for c in (1,2,g.Q-1,g.Q,g.Q+1,g.K*g.Q):
            m = g.Q**2*c
            root = ceil_cuberoot(m)
            assert (root-1)**3 < m <= root**3
    print("Error budget: 23/2 < 12. Scale and sparse-array checks passed at n=1,...,24")


def independent(g, word):
    # Second implementation. Expand every slot pair directly. Integer roots
    # are found by linear search, suitable only for this toy example.
    def radius(i,j):
        x,y = i-1,j-1
        v = 0
        for _ in range(3):
            x,a = divmod(x,g.ell)
            y,b = divmod(y,g.ell)
            v += (a-b)**2
        z = 0
        while (z+1)**2 <= v:
            z += 1
        return g.h*z
    active = [(j,x) for j,x in enumerate(word) if x]
    if not active:
        return F(0)
    d = sum(1/(radius(i,j)+3*g.h+2*g.s) for _,i in active for _,j in active)/(2*g.Q*g.Q)
    w = sum((1/max(g.s/2, radius(i,j)-2*g.h)
             for (a,i),(b,j) in combinations(active,2) if a//g.K == b//g.K),F(0))/g.Q
    h = F(0)
    for _,i in active:
        k = 1
        while k**3 < g.Q*g.Q*word.count(i):
            k+=1
        h+=k/(g.h*g.Q**2)
    return max(d-w,F(0))/h


def distances():
    # A true-scale test straddling the clipped-kernel boundary.
    tests = 0
    for n in (1,2,5,10):
        g = level(n)
        h,s = g.h,g.s
        cut = int(s/(2*h))
        for j in [0,1,2,cut-1,cut,cut+1,cut+2,cut+3,cut+4,g.ell-1]:
            A,B = g.ab(1,1+j)
            for a in (-2,-1,0,1,2,3):
                v = (j+a)*h
                if v <= 0:
                    continue
                assert 1/(v+5*h+2*s) <= A <= 1/(v+2*s)
                assert min(1/v, F(3,2)/s) <= B <= 1/v+20*h/s**2
                tests+=1
    print(f"Two kernel estimates: {tests} rational endpoint and transition tests")


def exhaustive():
    g = Grid(2,F(1,7),F(1,2),2,2,9)
    scores = []
    for word in product(range(g.d+1), repeat=g.Q*g.K):
        rows = [(1, word[:g.K]), (1,word[g.K:])]
        score = independent(g,word)
        assert score == evaluate(g,rows)[2]
        scores.append(score)
    b, top = moments(g)
    assert b == sum(x**(g.p+1) for x in scores)/sum(x**g.p for x in scores)
    assert 0 < b < top == max(scores)
    assert b**g.p*len(scores) >= top**g.p
    rows,T = witness(g,b)
    G,H,S = evaluate(g,rows)
    assert G - b*H > (2+b)*g.K**2/T
    print(f"Toy grid only: {len(scores)} arrays matched independently. Positive scores: {sum(x>0 for x in scores)}")
    print(f"Toy moment ratio = {b}, maximum = {top}, padding radius = {T}")
    print("The toy grid is not a term of the series. No full level was enumerated.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not run with -O. Assertions are needed.")
    ball_checks()
    uniform_constants()
    distances()
    exhaustive()
