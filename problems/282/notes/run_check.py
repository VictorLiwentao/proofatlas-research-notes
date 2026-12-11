"""Run-length decision procedure for the two sufficient conditions in the note."""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def conditions(R, t):
    if not R or min(R) < 0 or t < 1:
        raise ValueError("expected nonempty nonnegative run list and positive t")
    residue_test = len({r % t for r in R}) == len(set(R))
    for j in range(1, len(R)):
        left, right = len(R), j
        while right and R[left-1] == R[right-1]:
            left -= 1
            right -= 1
        if right == 0:
            return False, residue_test
        x, y = R[left-1], R[right-1]
        if (x-y) % t == 0 and (left if x > y else right) == 1:
            return False, residue_test
    # If no state has a direct escape, none reaches one.
    return True, residue_test


def split(word):
    runs = word.split('a')
    return len(runs[0]), tuple(map(len, runs[1:]))


def decide(u, v, R, t, *, right_divisor=False):
    R = tuple(R)
    collision, residues = conditions(R, t)
    if not (collision or residues):
        raise ValueError("presentation outside the certified criteria")
    x0, xx = split(u)
    y0, yy = split(v)
    if right_divisor and y0:
        raise ValueError("this divisor mode expects an empty leading b-run")
    if not right_divisor and x0 != y0:
        return False
    # Zero provenance means original; positive provenance is position in R.
    x = [(i, 0) for i in xx]
    y = [(i, 0) for i in yy]
    block = [(value, pos) for pos, value in enumerate(R, start=1)]
    while x and y:
        if collision and x[-1][1] and y[-1][1]:
            if x[-1][1] != len(R) or y[-1][1] != len(R):
                return False
            del x[-len(R):]
            del y[-len(R):]
            continue
        a, _ = x.pop()
        b, _ = y.pop()
        copies, rem = divmod(abs(a-b), t)
        if rem:
            return False
        if copies:
            (x if a < b else y).extend(block * copies)
    return not y and (right_divisor or not x)


def literal(u, v, W, cap=1500):
    """Independent letterwise comparison. None denotes an exhausted check budget."""
    for _ in range(cap):
        if not u or not v:
            return u == v
        if u[-1] == v[-1]:
            u, v = u[:-1], v[:-1]
        elif u[-1] == 'a':
            u, v = u[:-1] + W[:-1], v[:-1]
        else:
            u, v = u[:-1], v[:-1] + W[:-1]
    return None


def verify():
    equiv = div_tests = literal_agree = capped = 0
    small = [''.join(w) for n in range(5) for w in product('ab', repeat=n)]
    cases = [((0, 2), 1), ((2, 0, 3), 2), ((1, 1), 1),
             ((3, 1, 3), 3), ((6, 0, 1, 0, 2, 7), 1)]
    for R, t in cases:
        W = ''.join('a' + 'b'*r for r in R) + 'a' + 'b'*t
        collision, residues = conditions(R, t)
        assert collision or residues
        for x in small:
            for y in small:
                actual = decide(x, y, R, t)
                expected = literal(x, y, W, cap=100)
                if expected is None:
                    capped += 1
                else:
                    assert expected == actual, (R, t, x, y)
                    literal_agree += 1
                equiv += 1
            for j, letter in enumerate(x):
                if letter == 'a':
                    expanded = x[:j] + W + x[j+1:]
                    assert decide(x, expanded, R, t)
            if collision and len(R) >= 2 and R[-1] > 0:
                for z in small:
                    w = z+x
                    assert not decide(w, 'a'*(w.count('a')+1), R, t, right_divisor=True)
                    div_tests += 1
    print(f'{equiv} word pairs; {literal_agree} letterwise comparisons finished, {capped} capped.')
    print(f'{div_tests} checks of the right-divisor bound passed.')


if __name__ == '__main__':
    verify()
