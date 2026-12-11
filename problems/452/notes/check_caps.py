"""Five-terminal replacement rule and two abstract, incompatible signatures."""
from itertools import permutations, product
import json
from verify import FILE, STATES, IDS, PAIRS, key


def fits(labels, cap):
    a,b,c,d,e = labels
    if cap == "edge and star":
        return a == b and (c | d | e) == 63
    if cap == "path":
        if (a & b) or (d & e):
            return False
        return ((63 ^ a ^ b) | c | (63 ^ d ^ e)) == 63
    for start in PAIRS:
        edge = start
        for port in labels:
            if edge & port:
                break
            edge = 63 ^ edge ^ port
        else:
            if edge == start:
                return True
    return False


def all_caps():
    return {sum(1 << i for i,s in enumerate(STATES[5]) if fits([s[j] for j in p], cap))
            for p in permutations(range(5)) for cap in ("edge and star", "path", "pentagon")}


def pairings(colors):
    if not colors:
        yield []
        return
    for j in range(1, len(colors)):
        for rest in pairings(colors[1:j] + colors[j+1:]):
            yield [(colors[0],colors[j]), *rest]


def test_exchanges(mask):
    for i,s in enumerate(STATES[5]):
        if not mask >> i & 1:
            continue
        for matching in pairings(list(range(6))):
            options = []
            for a,b in matching:
                colors = (1 << a) | (1 << b)
                ports = [k for k,p in enumerate(s) if (p & colors).bit_count() == 1]
                if len(ports) == 4:
                    options.append([(colors,ports[0],v) for v in ports[1:]])
            # An actual extension determines how the four endpoints pair up.
            # Switching the other path differs only by a global color renaming.
            for paths in product(*options):
                compatible = True
                for chosen in range(1 << len(paths)):
                    labels = list(s)
                    for k,(colors,u,v) in enumerate(paths):
                        if chosen >> k & 1:
                            labels[u] ^= colors
                            labels[v] ^= colors
                    if not mask >> IDS[5][key(labels)] & 1:
                        compatible = False
                        break
                if compatible:
                    break
            else:
                return False
    return True


if __name__ == "__main__":
    caps = all_caps()
    assert len(caps) == 37
    bounds = [m for w,_,_,ms in json.loads(FILE.read_text()) if w == 5 for m in ms]
    assert all(any(c & m == c for c in caps) for m in bounds)
    x,y = 7653108478095833, 64404485559832102
    assert not x & y
    for m in (x,y):
        assert all(c & m for c in caps)
        assert test_exchanges(m)
    print(f"All {len(bounds)} five-port bounds contain a replacement cap.")
    print("Disjoint abstract signatures of sizes 26 and 30 pass all 37 closure tests "
          "and all simultaneous disjoint-color-pair exchanges.")
