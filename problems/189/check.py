"""Independent finite tests of the manuscript. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import fsum, log2

from formula import levels, words, embeddings

tolerance = 1e-11


def require(test, context):
    if not test:
        raise AssertionError(context)


def close(a, b):
    require(abs(a-b) <= tolerance, (a, b))


def H(weights):
    total = sum(weights.values())
    return fsum(-float(v/total)*log2(float(v/total)) for v in weights.values() if v)


def divergence(p, r):
    return fsum(float(v)*log2(float(v/r[x])) for x, v in p.items() if v)


def output(p, W):
    v = defaultdict(float)
    for x, a in p.items():
        for y, b in W[x].items():
            v[y] += a*float(b)
    return v


def info(p, W):
    return H(output(p, W)) - fsum(a*H(W[x]) for x, a in p.items())


def trace(x, mask):
    return ''.join(b for b, keep in zip(x, mask) if keep == '1')


def direct_channel(j, d):
    W = {}
    for x in words(j):
        counts, row = Counter(), Counter()
        for m in words(j):
            y = trace(x, m)
            counts[y] += 1
            row[y] += d**m.count('0') * (1-d)**m.count('1')
        require(counts == embeddings(x), x)
        require(sum(row.values()) == 1, (x, d))
        for y, a in row.items():
            require(a == counts[y]*d**(j-len(y))*(1-d)**len(y), (x, y, d))
        W[x] = row
    return W


def tree_test(d, depth=7):
    q = float(1-d)
    prev, delta = {'': 1.0}, 0.0
    S = loss = comparator = 0.0
    lower, upper, last_info = 0.0, q, 0.0
    for a in levels(float(d), depth):
        j, P = a.depth, a.law
        W = direct_channel(j, d)
        Q = {x: prev[x[:-1]]/2 for x in W}
        V = output(Q, W)
        close(sum(P.values()), 1.0)
        for x in W:
            close(log2(P[x]/Q[x]) + a.z, divergence(W[x], V))
            close(P[x], P[x.translate(str.maketrans('01', '10'))])
        if j == 1:
            close(a.z, q)
        if j == 2:
            close(2**a.z, (2**(2*q)+2**(2*q*q))/2)
            close(P['00']/P['01'], 2**(2*q*(1-q)))
        mutual = info(P, W)
        require(info(Q, W) <= a.z+tolerance and a.z <= mutual+tolerance, j)
        require(a.z >= last_info + q - H({0: d, 1: 1-d}) - tolerance, j)
        last_info = mutual
        # Comparison law is Bernoulli(1/3), consistent through all levels.
        L = {x: (2**x.count('0'))/3**j for x in W}
        D = divergence(L, P)
        close(divergence(L, Q), delta + 1 - H({0: 2, 1: 1}))
        comparator += info(L, W) + divergence(output(L, W), V)
        S += a.z
        close(S, comparator + D - j + H(L))
        delta = D
        length = Counter()
        for y, p in W['0'*j].items():
            length[len(y)] += p
        loss += H(length)
        T = j*(j+1)//2
        close(a.rate, S/T)
        close(a.lower, (S-loss)/T)
        close(a.upper, (S+j)/(T+j))
        lower = max(lower, a.lower, (mutual-H(length))/j)
        upper = min(upper, a.upper, max(divergence(row, V) for row in W.values())/j)
        require(lower <= upper + tolerance, j)
        prev = P
    print(f'd={d}: depths 1..{depth}, {sum(4**j for j in range(1,depth+1))} word-mask pairs,'
          ' change of measure, telescope and finite bounds OK')


def junction_test(d):
    # Integer weights. N1,N3 are independent uniform on {1,2}; total 6.
    # Independent bit laws: P_A(1)=1/3, P_D(1)=2/3, P_A(1)=1/3.
    tables = defaultdict(Counter)
    keys = ['X', 'Y', 'XY', 'N', 'L', 'NL', 'LY', 'NLY', 'XYN', 'XYNL']
    for i in (1, 2):
        for k in (1, 2):
            N = (i, 6-i-k, k)
            for x in words(6):
                pieces = (x[:i], x[i:-k], x[-k:])
                wx = 2**sum(p.count(b) for p, b in zip(pieces, '010'))
                for mask in words(6):
                    masks = (mask[:i], mask[i:-k], mask[-k:])
                    outputs = tuple(map(trace, pieces, masks))
                    y = ''.join(outputs)
                    L = tuple(map(len, outputs))
                    weight = (wx * d.numerator**mask.count('0')
                              * (d.denominator-d.numerator)**mask.count('1'))
                    values = dict(X=x, Y=y, N=N, L=L)
                    for name in keys:
                        tables[name][tuple(values[b] for b in name)] += weight
                    for s in range(3):
                        for name in ['N', 'XN', 'YN', 'XYN']:
                            parts = dict(X=pieces[s], Y=outputs[s], N=N[s])
                            tables[s, name][tuple(parts[b] for b in name)] += weight
    for table in tables.values():
        require(sum(table.values()) == 4*3**6*d.denominator**6, 'normalization')
    h = {t: H(c) for t, c in tables.items()}
    lhs = h['X']+h['Y']-h['XY']
    segment = sum(h[i,'XN']+h[i,'YN']-h[i,'N']-h[i,'XYN'] for i in range(3))
    gain = h['N']+h['L']-h['NL']
    uncertain = h['LY']-h['Y']
    rhs = segment + gain - uncertain
    # Two exact slack terms from the entropy chain rule.
    slack1 = h['LY'] + h['NL'] - h['NLY'] - h['L']
    slack2 = h['XYNL'] - h['XYN']
    close(lhs-rhs, slack1+slack2)
    require(min(slack1, slack2, gain, uncertain) >= -tolerance, 'junction')
    print(f'd={d}: 16384 split-word-mask triples, junction accounting OK'
          f' (slack {lhs-rhs:.8f} bits)')


def periodic_test(d, depth=8):
    # Uniform phase of ...001001... determines the whole raw future.
    # Sum the geometric waiting time modulo three, retaining B separately.
    q = 1-d
    raw = '001'
    jump = [q*d**k/(1-d**3) for k in range(3)]
    state = Counter()
    for phase in range(3):
        state[phase, 1, (phase+1)%3, raw[phase]] = q/3
        for k, p in enumerate(jump):
            i = (phase+1+k)%3
            state[phase, 0, (i+1)%3, raw[i]] += d*p/3
    last_A = last_V = 0.0
    last_U = float(q)
    for m in range(1, depth+1):
        require(sum(state.values()) == 1, 'geometric normalization')
        Z, FZ, FBZ, FB = Counter(), Counter(), Counter(), Counter()
        nxt = Counter()
        for (f, b, i, z), w in state.items():
            Z[z] += w
            FZ[f,z] += w
            FBZ[f,b,z] += w
            FB[f,b] += w
            if m < depth:
                for k, p in enumerate(jump):
                    t = (i+k)%3
                    nxt[f,b,(t+1)%3,z+raw[t]] += w*p
        A = H(FZ) - log2(3)
        V = H(Z)-A
        disclosure = A - (H(FBZ)-H(FB))
        close(disclosure, float(q)*(A-last_A))
        U = float(q)*(V-last_V)
        require(-tolerance <= U <= last_U+tolerance and V <= log2(3)+tolerance, m)
        last_A, last_V, last_U, state = A, V, U, nxt
    print(f'd={d}: periodic source, survivor identities and monotonicity through m={depth} OK')


def scale_test(d):
    # Compute the 4-word marginal of the explicit mixture in Theorem 6.1.
    # Enumerate covering blocks and offsets, independent of the trace code.
    source = Counter()
    for a in levels(float(d), 4):
        j = a.depth
        for offset in range(j):
            law = Counter({'': 1.0})
            while len(next(iter(law))) < offset+4:
                law = Counter({u+v: p*w for u, p in law.items()
                               for v, w in a.law.items()})
            for u, p in law.items():
                source[u[offset:offset+4]] += p/10
    close(sum(source.values()), 1.0)
    q = float(1-d)
    rate = q
    for r in (1, 2):
        tables = defaultdict(Counter)
        for x, mass in source.items():
            x = x[:2*r]
            for mask in words(2*r):
                u, v = trace(x[:r], mask[:r]), trace(x[r:], mask[r:])
                w = mass * float(d**mask.count('0') * (1-d)**mask.count('1'))
                obs = dict(X=x, U=u, V=v, Y=u+v, L=len(u))
                for t in ('U', 'V', 'UV', 'X', 'Y', 'XY', 'YL', 'XYL'):
                    tables[t][tuple(obs[c] for c in t)] += w
        h = {name: H(c) for name, c in tables.items()}
        cost1 = h['U'] + h['V'] - h['UV']
        cost2 = h['XY'] + h['YL'] - h['Y'] - h['XYL']
        require(min(cost1, cost2) >= -tolerance, 'nonnegative costs')
        rate -= (cost1 + cost2)/(2*r)
        close(rate, (h['X']+h['Y']-h['XY'])/(2*r))
        if r == 1:
            p = sum(v for x, v in source.items() if x[0] == x[1])
            close(cost1, q*q*(1-H({0:p, 1:1-p})))
            close(cost2, 2*q*float(d)*(1-p))
    print(f'd={d}: stationary mixture, two-scale losses and first-scale formulas OK')


def window_test(d, n=6, r=4):
    # Check the first-site approximation and single-mask Lipschitz bound in 4.1.
    masks = {z: d**z.count('0')*(1-d)**z.count('1') for z in words(n)}
    small = {z: d**z.count('0')*(1-d)**z.count('1') for z in words(r)}
    for w in ('0', '01', '000', '101'):
        k = len(w)
        fail = sum(p for z, p in small.items() if z.count('1') < k)
        f = {v: sum(p for z, p in small.items() if z[0] == '1'
                    and trace(v, z).startswith(w)) for v in words(r)}
        for x in words(n):
            counts = {}
            for z in masks:
                y = trace(x, z)
                counts[z] = sum(y.startswith(w, t) for t in range(len(y)))
            expected = sum(masks[z] * t for z, t in counts.items())
            truncated = sum(f[x[t:t+r]] for t in range(n-r+1))
            require(0 <= expected-truncated <= (n-r+1)*fail + r-1, 'window cost')
            for z, t in counts.items():
                for i in range(n):
                    if z[i] == '1':
                        other = z[:i]+'0'+z[i+1:]
                        require(abs(t-counts[other]) <= 2*k, 'mask sensitivity')
    print(f'd={d}: first-site truncation and mask sensitivity OK for n={n}, r={r}')


if __name__ == '__main__':
    print(f'Exact discrete counts and rational kernels. Absolute tolerance for logs: {tolerance:g}.')
    for prob in (F(1, 5), F(1, 2), F(4, 5)):
        tree_test(prob)
        junction_test(prob)
        periodic_test(prob)
        scale_test(prob)
        window_test(prob)
    print('All finite tests passed.')
