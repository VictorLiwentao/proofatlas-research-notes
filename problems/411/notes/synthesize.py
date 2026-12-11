"""Search unrestricted positive additive valuations for four agents and ten goods.

Requires NumPy and libz3. Each solver model is converted to exact integers
and checked against every complete allocation. A timeout is inconclusive.
"""
import ctypes
import ctypes.util
from fractions import Fraction
from math import gcd, lcm
import re
import sys

import numpy as np


def parse_values(reply):
    tokens = iter(re.findall(r"\(|\)|[^\s()]+", reply))

    def parse(t):
        if t != "(":
            return t
        items = []
        for token in tokens:
            if token == ")":
                return items
            items.append(parse(token))
        raise ValueError("unterminated model")

    def rational(x):
        if isinstance(x, str):
            return Fraction(x)
        if x[0] == "/":
            return rational(x[1]) / rational(x[2])
        if x[0] == "-":
            return -rational(x[1])
        raise ValueError(x)

    return {name: rational(value) for name, value in parse(next(tokens))}


def main(rounds, batch, seed, timeout):
    n, m = 4, 10
    rng = np.random.default_rng(seed)
    z3 = ctypes.CDLL(ctypes.util.find_library("z3"))
    ptr = ctypes.c_void_p

    def api(name, args, ret):
        func = getattr(z3, "Z3_" + name)
        func.argtypes, func.restype = args, ret
        return func

    cfg = api("mk_config", [], ptr)()
    ctx = api("mk_context", [ptr], ptr)(cfg)
    evaluate = api("eval_smtlib2_string", [ptr, ctypes.c_char_p], ctypes.c_char_p)

    def smt(command):
        result = evaluate(ctx, command.encode()).decode().strip()
        if "(error" in result:
            raise RuntimeError(result)
        return result

    names = [[f"w{i}_{g}" for g in range(m)] for i in range(n)]
    allnames = sum(names, [])
    smt(f"(set-logic QF_LRA)(set-option :timeout {timeout})(set-option :random-seed {seed})")
    smt("".join(f"(declare-const {w} Real)(assert (>= {w} 1))" for w in allnames))
    # Relabelling goods and making a small perturbation preserve a counterexample.
    smt("".join(f"(assert (>= (- {a} {b}) 1))" for a,b in zip(names[0], names[0][1:])))
    masks = np.zeros((n**m, n), dtype=np.uint16)
    indices = np.arange(n**m)
    for g in range(m):
        masks[indices, (indices >> (2*g)) % n] |= 1 << g

    def addend(i, bits):
        items = [w for g, w in enumerate(names[i]) if bits & (1 << g)]
        return items[0] if len(items) == 1 else "(+ " + " ".join(items) + ")" if items else "0"

    def block(assignment):
        options = []
        for i, own in enumerate(assignment):
            for j, target in enumerate(assignment):
                if i == j or target.bit_count() < 2:
                    continue
                for g in range(m):
                    if target & (1 << g):
                        left = addend(i, target ^ (1 << g))
                        options.append(f"(>= (- {left} {addend(i, own)}) 1)")
        return "(assert (or " + " ".join(options) + "))"

    for step in range(rounds):
        status = smt("(check-sat)")
        if status != "sat":
            print("solver:", status, "after", step, "models", flush=True)
            return
        values = parse_values(smt("(get-value (" + " ".join(allnames) + "))"))
        rows = []
        for agent in names:
            den = lcm(*(values[w].denominator for w in agent))
            row = [int(values[w]*den) for w in agent]
            div = gcd(*row)
            rows.append([v//div for v in row])
        possible = indices
        for i, row in enumerate(rows):
            # Use arbitrary-precision objects if int64 would overflow.
            sums = np.zeros(1 << m, dtype=np.int64 if sum(row)<2**62 else object)
            trimmed = sums.copy()
            for bits in range(1, 1 << m):
                bit = bits & -bits
                sums[bits] = sums[bits ^ bit] + row[bit.bit_length()-1]
                trimmed[bits] = sums[bits] - min(row[g] for g in range(m) if bits&(1<<g))
            a = masks[possible]
            possible = possible[sums[a[:,i]] >= trimmed[a].max(axis=1)]
        print(step+1, len(possible), rows, flush=True)
        if not len(possible):
            print("candidate counterexample: check independently", flush=True)
            return
        for a in rng.choice(possible, min(batch, len(possible)), replace=False):
            smt(block([int(v) for v in masks[a]]))
    print("search budget reached", flush=True)


if __name__ == "__main__":
    main(*(int(x) for x in sys.argv[1:]))
