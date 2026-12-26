import sys
import time
import resource
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments import dag

n = int(sys.argv[1])
assert n >= 3

def reachable(root):
    seen = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node in seen:
            continue
        seen.add(node)
        op, *args = dag.nodes[node]
        if op in ("AND", "OR"):
            stack.extend(args)
    return len(seen)

clauses = []
for i, j, k in combinations(range(1, n + 1), 3):
    clauses.extend([
        (i, j, -k),
        (i, -j, k),
        (-i, j, k)
    ])

start = time.perf_counter()
root = dag.TRUE

for clause in clauses:
    c = dag.FALSE
    for v in clause:
        c = dag.gate("OR", c, dag.literal(v))
    root = dag.gate("AND", root, c)

root = dag.compact(root)
counts = [reachable(root)]

for x in range(n, 0, -1):
    root = dag.eliminate_local(root, x)
    root = dag.compact(root)
    counts.append(reachable(root))

elapsed = time.perf_counter() - start

assert root == dag.TRUE

print("Variables:", n)
print("Clauses:", len(clauses))
print("Reachable nodes:", *counts)
print("Decision: SAT")
print("Runtime:", round(elapsed, 6))
print("Peak RSS:", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
