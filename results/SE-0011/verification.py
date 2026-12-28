import sys
from itertools import combinations, product
from pathlib import Path
from time import perf_counter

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
            assert 1 <= abs(v) <= m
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

    expected = 1 | (1 << (size - 1))
    assert values[root] == expected, ("Semantic mismatch", m)
    return size, len(values)

stages = assignments = 0

for n in range(6, 11):
    start = perf_counter()
    root = dag.compact(dag.TRUE)

    for variables in combinations(range(1, n + 1), 3):
        for signs in product((-1, 1), repeat=3):
            if abs(sum(signs)) == 3:
                continue
            clause = dag.FALSE
            for s, v in zip(signs, variables):
                clause = dag.gate(
                    "OR", clause, dag.literal(s * v)
                )
            root = dag.gate("AND", root, clause)

    root = dag.compact(root)
    count, nodes = verify(root, n)
    assignments += count
    stages += 1
    log = [nodes]

    for x in range(n, 0, -1):
        root = dag.compact(dag.eliminate(root, x))
        count, nodes = verify(root, x - 1)
        assignments += count
        stages += 1
        log.append(nodes)

    print(f"PASS: n={n}, nodes={log}, "
          f"seconds={perf_counter()-start:.6f}")

print(f"PASS: {stages} semantic stages")
print(f"PASS: {assignments} assignment comparisons")
