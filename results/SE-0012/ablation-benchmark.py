from ablation import Engine, metrics
from memoization import clauses_for, ORDER
from oracle import models, verify, project

stages = 0

for family in ["majority", "random"]:
    clauses = clauses_for(family)

    for disabled in [
        None, "constants", "interning",
        "idempotence", "flattening", "complement"
    ]:
        e = Engine(disabled)
        root = e.gate("A", (
            e.gate("O", (e.lit(v) for v in c))
            for c in clauses
        ))

        remaining = list(range(1,9))
        expected = models(clauses,8)
        verify(root,remaining,expected)
        trace = [metrics(root)]
        stages += 1
        initial_calls = e.calls

        for x in ORDER:
            root = e.exists(root,x)
            expected = project(expected,remaining,x)
            remaining.remove(x)
            verify(root,remaining,expected)
            trace.append(metrics(root))
            stages += 1

        print(family, "disabled:", disabled)
        print("Physical nodes:", [r[0] for r in trace])
        print("Structural nodes:", [r[1] for r in trace])
        print("Edges:", [r[2] for r in trace])
        print("Peak physical:", max(r[0] for r in trace))
        print("Peak edges:", max(r[2] for r in trace))
        print("Registry:", len(e.registry))
        print("Allocations:", e.allocations)
        print("Gate calls:", e.calls)
        print("Elimination gate calls:", e.calls-initial_calls)
        print("PASS: 9 semantic stages")

assert stages == 108
print("PASS: 12 configurations")
print("PASS: 108 semantic stages")
