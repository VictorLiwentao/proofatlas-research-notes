"""Verify an inductive certificate for the six-perfect-matching cover.

Run without arguments to verify the bundled JSON. Use --generate to regenerate it.
The only dependency is the Python standard library.
"""
import argparse
import json
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path

FILE = Path(__file__).with_name("invariant.json")
PAIRS = tuple((1 << i) | (1 << j) for i, j in combinations(range(6), 2))


def key(labels):
    """Boundary incidences of the six colors, up to color permutation."""
    return tuple(sorted(sum(1 << i for i, label in enumerate(labels) if label >> c & 1)
                        for c in range(6)))


def five_port_states():
    triples = [sum(1 << i for i in p) for p in combinations(range(5), 3)]
    columns = [(1, 2, 4, 8, 16, 31)]
    for a, b in combinations_with_replacement(triples, 2):
        state = [a, b]
        for i in range(5):
            state.extend([1 << i] * (2 - ((a >> i) & 1) - ((b >> i) & 1)))
        columns.append(tuple(sorted(state)))
    return [tuple(sum(1 << c for c, col in enumerate(state) if col >> i & 1)
                  for i in range(5)) for state in columns]


STATES = {3: [(3, 12, 48)], 5: five_port_states()}
IDS = {w: {key(s): i for i, s in enumerate(states)} for w, states in STATES.items()}


def apply(mask, rows):
    out = 0
    while mask:
        bit = mask & -mask
        out |= rows[bit.bit_length() - 1]
        mask -= bit
    return out


def width_after(w, used):
    return w + 3 - 2 * used.bit_count()


@lru_cache(None)
def moves(w):
    return [sum(1 << i for i in group)
            for r in range(4) if 0 <= w + 3 - 2*r <= 6
            for group in combinations(range(w), r)]


@lru_cache(None)
def drop(mask, used, width):
    """Remove consumed ports and renumber the survivors in order."""
    ports = [i for i in range(width) if not (used >> i & 1)]
    return sum(1 << j for j, i in enumerate(ports) if mask >> i & 1)


@lru_cache(None)
def geometry_step(geometry, width, used):
    """Update components and terminal splits of internal bridges."""
    components, splits = geometry
    hit = [c for c in components if c & used]
    if width_after(width, used) == 0:
        connected = len(hit) == len(components)
        old_bridges_removed = all(a & used and b & used for a, b in splits)
        new_edges_on_cycles = all((c & used).bit_count() >= 2 for c in hit)
        return ((), ()) if connected and old_bridges_removed and new_edges_on_cycles else None

    new_ports = (1 << (3 - used.bit_count())) - 1
    merged = new_ports << (width - used.bit_count())
    for c in hit:
        merged |= drop(c, used, width)
    if merged.bit_count() < 2:
        return None
    remaining = [drop(c, used, width) for c in components if not c & used]
    next_components = tuple(sorted([merged, *remaining]))
    next_splits = set()
    for a, b in splits:
        if a & used and b & used:
            continue
        if a & used or b & used:
            detached = drop(b if a & used else a, used, width)
            a, b = detached, merged ^ detached
        else:
            a, b = drop(a, used, width), drop(b, used, width)
        if not a or not b:
            return None
        next_splits.add(tuple(sorted((a, b))))
    for c in hit:
        if (c & used).bit_count() == 1:
            detached = drop(c, used, width)
            if not detached or detached == merged:
                return None
            next_splits.add(tuple(sorted((detached, merged ^ detached))))
    return next_components, tuple(sorted(next_splits))


@lru_cache(None)
def complete_colors(available):
    if not available:
        return [()]
    return [(p,) + tail for p in PAIRS if p & available == p
            for tail in complete_colors(available ^ p)]


@lru_cache(None)
def color_step(state, used):
    consumed = 0
    other = []
    for i, pair in enumerate(state):
        if used >> i & 1:
            if consumed & pair:
                return []
            consumed |= pair
        else:
            other.append(pair)
    return [tuple(other) + tail for tail in complete_colors(63 ^ consumed)]


@lru_cache(None)
def transfer_rows(width, first, second):
    final_width = width_after(width_after(width, first), second)
    rows = []
    for state in STATES[width]:
        possible = set()
        for mid in color_step(state, first):
            for end in color_step(mid, second):
                possible.add(IDS[final_width][key(end)])
        rows.append(sum(1 << i for i in possible))
    return tuple(rows)


@lru_cache(None)
def actions(w):
    out = []
    for perm in permutations(range(w)):
        relabel = tuple(sum(1 << j for j, i in enumerate(perm) if mask >> i & 1)
                        for mask in range(1 << w))
        act = tuple(1 << IDS[w][key(tuple(s[i] for i in perm))] for s in STATES[w])
        out.append((relabel, act))
    return out


@lru_cache(None)
def relabel_geometry(geometry, w):
    components, splits = geometry
    best = None
    acts = []
    for p, act in actions(w):
        candidate = (tuple(sorted(p[c] for c in components)),
                     tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in splits)))
        if best is None or candidate < best:
            best, acts = candidate, [act]
        elif candidate == best:
            acts.append(act)
    return best, acts


@lru_cache(None)
def canonical(geometry, w, mask):
    best, acts = relabel_geometry(geometry, w)
    return best, min(apply(mask, p) for p in acts)


@lru_cache(None)
def steps(geometry, width):
    out = set()
    for first in moves(width):
        mid = width_after(width, first)
        if not mid:
            continue
        shape = geometry_step(geometry, width, first)
        if shape is None:
            continue
        for second in moves(mid):
            final = width_after(mid, second)
            if final not in STATES:
                continue
            new_shape = geometry_step(shape, mid, second)
            if new_shape is not None:
                out.add((final, new_shape, transfer_rows(width, first, second)))
    return out


START = (3, ((7,), ()), 1)


def successors(w, shape, mask):
    for v, new_shape, transfer in steps(shape, w):
        normalized_shape, normalized_mask = canonical(new_shape, v, apply(mask, transfer))
        yield v, normalized_shape, normalized_mask


def generate():
    queue = deque([START])
    families = defaultdict(set)
    families[START[:2]].add(START[2])
    while queue:
        w, shape, mask = queue.popleft()
        if mask not in families[w, shape]:
            continue
        for v, other_shape, new in successors(w, shape, mask):
            known = families[v, other_shape]
            if any(old & new == old for old in known):
                continue
            known.difference_update([old for old in known if new & old == new])
            known.add(new)
            queue.append((v, other_shape, new))
    records = [[w, c, s, sorted(masks)] for (w, (c, s)), masks in sorted(families.items())]
    FILE.write_text(json.dumps(records, separators=(",", ":")) + "\n")


def verify():
    families = {}
    for w, components, splits, masks in json.loads(FILE.read_text()):
        shape = tuple(components), tuple(map(tuple, splits))
        assert (w, shape) not in families
        assert all(0 < m < 1 << len(STATES[w]) for m in masks)
        families[w, shape] = set(masks)
    assert START[2] in families[START[:2]]
    total = 0
    for (w, shape), masks in families.items():
        for mask in masks:
            if w == 3 and geometry_step(shape, w, 7) is not None:
                assert mask == 1 and color_step(STATES[3][0], 7) == [()]
            for v, dest, result in successors(w, shape, mask):
                assert any(m & result == m for m in families[v, dest])
                total += 1
    print(f"Verified {len(families)} terminal geometries, "
          f"{sum(map(len, families.values()))} signature bounds, {total} successor checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        generate()
    verify()
