import sys
import time
import resource
from collections import Counter
from random import Random
from pathlib import Path
from importlib import import_module

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
module = "dag" if Path("experiments/dag.py").exists() else "SA-0005"
dag = import_module("experiments." + module)

target = int(sys.argv[1])
trial = int(sys.argv[2])
mode = sys.argv[3]
assert mode in ("fixed", "adaptive", "frequency")
rng = Random(42)

for n in range(8, target + 1, 2):
    for t in range(1, 6):
        clauses = [
            tuple(v * rng.choice((-1, 1))
                  for v in rng.sample(range(1, n + 1), 3))
            for _ in range(int(4.26 * n))
        ]
        if n == target and t == trial:
            break

start = time.perf_counter()
root = dag.TRUE

for clause in clauses:
    c = dag.FALSE
    for v in clause:
        c = dag.gate("OR", c, dag.literal(v))
    root = dag.gate("AND", root, c)

transient = len(dag.nodes)
root = dag.compact(root)
initial = retained = len(dag.nodes)

remaining = set(range(1, target + 1))
if mode == "frequency":
    counts = Counter(abs(v) for clause in clauses for v in clause)
    order = iter(sorted(remaining, key=lambda v: (counts[v], v)))
while remaining:
    x = (dag.choose_variable(root, remaining)
         if mode == "adaptive" else next(order)
         if mode == "frequency" else min(remaining))
    remaining.remove(x)
    root = dag.eliminate_local(root, x)
    transient = max(transient, len(dag.nodes))
    root = dag.compact(root)
    retained = max(retained, len(dag.nodes))

elapsed = time.perf_counter() - start

assert root in (dag.TRUE, dag.FALSE)

print("Mode:", mode)
print("Variables:", target)
print("Trial:", trial)
print("Decision:", "SAT" if root == dag.TRUE else "UNSAT")
print("Initial nodes:", initial)
print("Peak retained registry:", retained)
print("Peak sampled transient registry:", transient)
print("Runtime:", round(elapsed, 6))
print("Peak RSS:", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
