import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments import dag

def verify(root, m):
    size = 1 << m
    full = (1 << size) - 1
    literals = {
        x: sum(1 << a for a in range(size)
               if a & (1 << (x - 1)))
        for x in range(1, m + 1)
    }

    values = {}
    stack = [(root, False)]

    while stack:
        node, expanded = stack.pop()
        if node in values:
            continue

        op, *args = dag.nodes[node]

        if op == "CONST":
            values[node] = full if args[0] else 0
        elif op == "LIT":
            v = args[0]
            assert 1 <= abs(v) <= m, ("Unexpected variable", v)
            mask = literals[abs(v)]
            values[node] = mask if v > 0 else full ^ mask
        elif op in ("AND", "OR"):
            a, b = args
            if expanded:
                values[node] = (
                    values[a] & values[b] if op == "AND"
                    else values[a] | values[b]
                )
            else:
                stack.extend([
                    (node, True), (b, False), (a, False)
                ])
        else:
            raise AssertionError(("Unknown operation", op))

    expected = sum(
        1 << a for a in range(size)
        if m <= 2 or a == 0 or a.bit_count() >= m - 1
    )

    assert values[root] == expected, ("Semantic mismatch", m)
    return size

stages = assignments = 0

for n in range(6, 16):
    root = dag.compact(dag.TRUE)

    for i, j, k in combinations(range(1, n + 1), 3):
        for clause in ((i, j, -k), (i, -j, k), (-i, j, k)):
            c = dag.FALSE
            for v in clause:
                c = dag.gate("OR", c, dag.literal(v))
            root = dag.gate("AND", root, c)

    root = dag.compact(root)
    assignments += verify(root, n)
    stages += 1

    for x in range(n, 0, -1):
        root = dag.compact(dag.eliminate_local(root, x))
        assignments += verify(root, x - 1)
        stages += 1

    print(f"PASS: n={n}, {n+1} semantic stages")

print(f"PASS: {stages} semantic stages")
print(f"PASS: {assignments} assignment comparisons")
