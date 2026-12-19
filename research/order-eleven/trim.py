"""Discard unused derivations and check the reduced trace from the same base."""
from array import array
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import verify


def trim(graph, source, destination):
    steps = {}
    last = None
    for line in source.open('rb'):
        tokens = line.split()
        if tokens[1] == b'd':
            continue
        index = int(tokens[0])
        assert index > len(graph.cs) and index not in steps and tokens[-1] == b'0'
        row = array('i', map(int, tokens[1:-1]))
        steps[index] = row
        if row[0] == 0:
            last = index
            break
    if last is None:
        raise ValueError('No empty clause in the original trace')
    pending = [last]
    keep = set()
    while pending:
        index = pending.pop()
        if index in keep:
            continue
        keep.add(index)
        if index > len(graph.cs):
            row = steps[index]
            pending.extend(row[row.index(0) + 1:])
    initial = [index for index in keep if index <= len(graph.cs)]
    print(len(initial), 'initial clauses cited, including',
          sum(graph.ks[index - 1] == 'signed' for index in initial), 'signed witnesses')
    with destination.open('x') as output:
        for index, row in steps.items():
            if index in keep:
                print(index, *row, 0, file=output)
    verify.check(graph, destination)


if __name__ == '__main__':
    graph = verify.instance()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        target = Path(sys.argv[1]) if len(sys.argv) > 1 else directory / 'reduced.lrat'
        trim(graph, verify.solve(graph, directory), target)
