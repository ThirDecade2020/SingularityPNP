import time, resource
from itertools import product
from random import Random
from pathlib import Path
from importlib import import_module
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
module = "dag" if Path("experiments/dag.py").exists() else "SA-0005"
dag = import_module("experiments." + module)

rng = Random(42)
checks = 0

for n in (8, 10, 12, 14, 16):
    for trial in range(5):
        clauses = [
            tuple(v * rng.choice((-1, 1))
                  for v in rng.sample(range(1, n + 1), 3))
            for _ in range(int(4.26 * n))
        ]

        expected = any(
            all(any(bits[abs(v)-1] == (v > 0)
                    for v in clause) for clause in clauses)
            for bits in product((False, True), repeat=n)
        )

        start = time.perf_counter()
        root = dag.compact(dag.TRUE)

        for clause in clauses:
            c = dag.FALSE
            for v in clause:
                c = dag.gate("OR", c, dag.literal(v))
            root = dag.gate("AND", root, c)

        root = dag.compact(root)

        for x in range(1, n + 1):
            root = dag.compact(dag.eliminate_local(root, x))

        elapsed = time.perf_counter() - start
        if root != (dag.TRUE if expected else dag.FALSE):
            raise AssertionError((n, trial))

        checks += 1
        print(n, trial + 1, "SAT" if expected else "UNSAT", "PASS", round(elapsed, 6),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

print(f"PASS: {checks} randomized 3-SAT checks")
