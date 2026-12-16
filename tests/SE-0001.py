from itertools import product, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from importlib import import_module

directory = Path(__file__).resolve().parents[1] / "experiments"
module = "dag" if (directory / "dag.py").exists() else "SA-0005"
dag = import_module("experiments." + module)

pool = list(product((1, -1), (2, -2), (3, -3)))
checks = 0

for mask in range(256):
    clauses = [c for i, c in enumerate(pool) if mask & (1 << i)]

    expected = any(
        all(any(bits[abs(v)-1] == (v > 0) for v in c)
            for c in clauses)
        for bits in product((False, True), repeat=3)
    )

    for order in permutations((1, 2, 3)):
        root = dag.compact(dag.TRUE)

        for clause in clauses:
            c = dag.FALSE
            for v in clause:
                c = dag.gate("OR", c, dag.literal(v))
            root = dag.gate("AND", root, c)

        for x in order:
            root = dag.compact(dag.eliminate_local(root, x))

        assert root == (dag.TRUE if expected else dag.FALSE)
        checks += 1

print(f"PASS: {checks} exhaustive bounded regression checks")
