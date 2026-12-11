"""Compile the orbit enumerator in a temporary directory and solve exact integer cuts."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from scipy.sparse import coo_array
from scipy.sparse.csgraph import breadth_first_order, maximum_flow


def run(binary, vertices, mode):
    dimension = vertices * (vertices - 1) // 2
    arguments = ([binary, str(Path(__file__).with_name('graph8.g6')), mode]
                 if vertices == 8 else [binary, str(vertices), mode])
    generated = subprocess.check_output(arguments, text=True)
    records = [list(map(int, line.split())) for line in generated.splitlines()]
    assert sum(size for _, size, *_ in records) == 2**dimension
    assert records[0][0] == 0 and records[-1][0] == 2**dimension - 1
    weights = [size * (2 * mask.bit_count() - dimension) for mask, size, *_ in records]
    required = sum(-w for w in weights if w < 0)
    assert required < 2**31 - 1
    source = len(weights)
    sink = source + 1
    rows, cols, capacities = [], [], []

    def add(i, j, cap):
        rows.append(i)
        cols.append(j)
        capacities.append(cap)

    for i, (_, _, *targets) in enumerate(records):
        if weights[i] < 0:
            add(source, i, -weights[i])
        if weights[i] > 0:
            add(i, sink, weights[i])
        for target in targets:
            add(i, target, required + 1)
    add(0, len(weights) - 1, required + 1)
    graph = coo_array((np.array(capacities, dtype=np.int64), (rows, cols)),
                      shape=(sink + 1, sink + 1)).tocsr()
    flow = maximum_flow(graph, source, sink)
    assert not (flow.flow + flow.flow.transpose()).count_nonzero()
    net = np.asarray(flow.flow.sum(axis=1)).ravel()
    assert all(net[:source] == 0)
    assert net[source] == flow.flow_value and net[sink] == -flow.flow_value
    remaining = graph - flow.flow
    remaining.eliminate_zeros()
    assert np.all(remaining.data > 0)
    reachable = set(breadth_first_order(remaining, source, return_predecessors=False))
    selected = {i for i in reachable if i < source}
    assert all(set(records[i][2:]) <= selected for i in selected)
    assert 0 not in selected or len(records) - 1 in selected
    cut = sum(capacity for i, j, capacity in zip(rows, cols, capacities)
              if i in reachable and j not in reachable)
    assert cut == flow.flow_value
    optimum = sum(weights[i] for i in selected)
    assert optimum == cut - required
    print(mode, vertices, dimension, len(records), len(capacities), required, int(cut), optimum,
          len(selected) if optimum < 0 else '', flush=True)


if __name__ == '__main__':
    with TemporaryDirectory() as work:
        executable = str(Path(work) / 'graph-orbits')
        source = Path(__file__).with_name('orbits.cpp')
        subprocess.run(['g++', '-O2', '-std=c++17', str(source), '-o', executable], check=True)
        print('mode vertices edges orbits arcs deficit cut surplus selected_if_negative', flush=True)
        for mode in ['swaps', 'all']:
            for v in range(3, 8):
                run(executable, v, mode)
        atlas_source = Path(__file__).with_name('atlas8.cpp')
        subprocess.run(['g++', '-O3', '-std=c++17', str(atlas_source), '-o', executable], check=True)
        run(executable, 8, '71')
