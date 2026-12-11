"""Compare the terminal-split update to explicit edge deletion on its bridge forest."""
import json
from verify import FILE, geometry_step, moves, width_after


def forest(shape, w):
    comps, splits = shape
    edges, nodes = [], []
    ports = [None]*w
    for comp in comps:
        base = comp & -comp
        clusters = {comp}
        for a, b in splits:
            if a | b == comp:
                clusters.add(b if a & base else a)
        ids = {}
        for cluster in sorted(clusters, key=int.bit_count, reverse=True):
            idx = len(nodes)
            nodes.append(idx)
            ids[cluster] = idx
            if cluster != comp:
                parent = min((x for x in ids if x != cluster and x & cluster == cluster),
                             key=int.bit_count)
                edges.append((idx, ids[parent]))
            for i in range(w):
                if cluster >> i & 1:
                    ports[i] = idx
    return nodes, edges, ports


def explicit_step(shape, w, mask):
    nodes, edges, ports = forest(shape, w)
    vertex = len(nodes)
    nodes.append(vertex)
    used = [i for i in range(w) if mask >> i & 1]
    edges.extend((ports[i], vertex) for i in used)
    new_ports = [v for i, v in enumerate(ports) if i not in used] + [vertex]*(3-len(used))

    def components(omit=None):
        todo = set(nodes)
        groups = []
        while todo:
            part = {min(todo)}
            while True:
                before = len(part)
                for i, (a, b) in enumerate(edges):
                    if i != omit and (a in part or b in part):
                        part.update((a, b))
                if len(part) == before:
                    break
            groups.append(part)
            todo -= part
        return groups

    def port_mask(part):
        return sum(1 << i for i, v in enumerate(new_ports) if v in part)

    original = components()
    if not new_ports and len(original) != 1:
        return None
    if new_ports and any(port_mask(v).bit_count() < 2 for v in original):
        return None
    splits = set()
    for i in range(len(edges)):
        parts = components(i)
        if len(parts) != len(original):
            a, b = [port_mask(p) for p in parts if p not in original]
            if not a or not b:
                return None
            splits.add(tuple(sorted((a,b))))
    return tuple(sorted(port_mask(v) for v in original if new_ports)), tuple(sorted(splits))


if __name__ == "__main__":
    tested = set()
    for w, comps, splits, _ in json.loads(FILE.read_text()):
        shape = tuple(comps), tuple(map(tuple, splits))
        for j in moves(w):
            tested.add((shape,w,j))
            mid = explicit_step(shape,w,j)
            size = width_after(w,j)
            if mid is not None and size:
                tested.update((mid,size,k) for k in moves(size))
    for shape,w,j in tested:
        assert explicit_step(shape,w,j) == geometry_step(shape,w,j), (shape,w,j)
    print(f"Verified {len(tested)} structural updates by deleting edges explicitly.")
