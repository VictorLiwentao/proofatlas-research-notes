"""Check explicit strong shift equivalence certificates using SymPy and exact integers."""
from fractions import Fraction

from sympy import Matrix, diag, eye, zeros


def block(p, x, q):
    return p.row_join(x).col_join(zeros(q.rows, p.cols).row_join(q))


def check_step(p, q, x, y, r, s):
    assert all(a.is_Integer and a >= 0 for a in list(r) + list(s))
    assert r * s == block(p, x, q)
    assert s * r == block(p, y, q)


def shear_step(p, q, x, unit, sign):
    if sign == 1:
        t = x - unit * q
        y = t + p * unit
    else:
        t = x - p * unit
        y = t + unit * q
    u = block(eye(p.rows), unit, eye(q.rows))
    v = block(p, t, q)
    r, s = (u, v) if sign == 1 else (v, u)
    check_step(p, q, x, y, r, s)
    return y


def enlarge(p, q, x):
    left = diag(p, eye(q.rows))
    right = block(eye(p.rows), x, q)
    check_step(p, q, x, p * x, right, left)
    x = p * x
    left = diag(eye(p.rows), q)
    right = block(p, x, eye(q.rows))
    check_step(p, q, x, x * q, left, right)
    return x * q


def check_constructive_chain(p, q, x, y, z):
    """Inputs in these examples have primitive blocks and nonzero couplings."""
    assert y - x == p * z - z * q
    assert min(x) >= 0 and max(x) > 0 and min(y) >= 0 and max(y) > 0
    if x == y:
        return 0
    margin = max(sum(row) for row in p.tolist()) + max(sum(col) for col in q.T.tolist())
    enlargements = 0
    while min(min(x), min(y)) < 2 * margin:
        x = enlarge(p, q, x)
        y = enlarge(p, q, y)
        z = p * z * q
        enlargements += 1
    events = []
    for i in range(z.rows):
        for j in range(z.cols):
            value = int(z[i, j])
            for k in range(1, abs(value) + 1):
                events.append((Fraction(k, abs(value)), i, j, 1 if value > 0 else -1))
    for _, i, j, sign in sorted(events):
        unit = zeros(z.rows, z.cols)
        unit[i, j] = 1
        assert min(x) >= margin
        x = shear_step(p, q, x, unit, sign)
    assert x == y
    return 4 * enlargements + len(events)


def main():
    p = Matrix([[1, 1], [1, 0]])
    q = Matrix([[2]])
    x, y = Matrix([1, 0]), Matrix([0, 3])
    assert (p - 2 * eye(2)).det() == 1
    check_step(p, q, x, p*x, block(eye(2), x, q), diag(p, eye(1)))
    assert shear_step(p, q, p*x, Matrix([0, 1]), -1) == y
    lengths = [check_constructive_chain(p, q, x, y, Matrix([-1, -2]))]

    # A genuinely rectangular coupling with mixed signs, ties and zero entries.
    p = Matrix([[1, 1], [1, 2]])
    q = Matrix([[1, 1, 1], [1, 1, 1], [1, 1, 1]])
    z = Matrix([[1, -2, 0], [-1, 0, 2]])
    change = p*z - z*q
    x = change.applyfunc(lambda entry: max(-entry, 0))
    y = x + change
    lengths.append(check_constructive_chain(p, q, x, y, z))

    # A large initial margin leaves the mixed-sign schedule intact.
    x = 20 * Matrix.ones(2, 3)
    lengths.append(check_constructive_chain(p, q, x, x + change, z))

    p, q = Matrix([[2]]), Matrix([[7]])
    for a in (1, 2, 4):
        x = Matrix([[a]])
        check_step(p, q, x, 2*x, block(eye(1), x, q), diag(p, eye(1)))
    assert shear_step(p, q, Matrix([[8]]), eye(1), 1) == Matrix([[3]])
    residues = {1}
    while True:
        new = residues | {k * r % 5 for k in (2, 7) for r in residues}
        if new == residues:
            break
        residues = new
    assert residues == {1, 2, 3, 4}
    print("Both compact positive certificates and the mod-5 obstruction checked.")
    print("Constructive chains checked in both product orders:", *lengths)


if __name__ == "__main__":
    main()
