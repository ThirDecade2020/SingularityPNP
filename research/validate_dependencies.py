import hashlib
import json
from pathlib import Path

def validate(registry, root):
    order = []
    visiting = set()
    visited = set()

    def visit(claim):
        if claim in visiting:
            raise ValueError(f"Circular dependency: {claim}")
        if claim in visited:
            return
        if claim not in registry:
            raise ValueError(f"Unknown claim: {claim}")

        visiting.add(claim)
        for path in registry[claim]["derivations"]:
            for dep in path:
                visit(dep["claim"])
        visiting.remove(claim)
        visited.add(claim)
        order.append(claim)

    for claim in registry:
        visit(claim)

    supported = {}

    for claim in order:
        record = registry[claim]
        file = root / record["file"]
        current = hashlib.sha256(file.read_bytes()).hexdigest()

        supported[claim] = (
            current == record["revision"]
            and any(
                all(
                    supported[dep["claim"]]
                    and registry[dep["claim"]]["revision"]
                    == dep["revision"]
                    for dep in path
                )
                for path in record["derivations"]
            )
        )

    return supported

if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    registry = json.loads(
        (root / "research/dependencies.json").read_text()
    )

    results = validate(registry, root)

    for claim, valid in sorted(results.items()):
        print(claim, "CONSISTENT" if valid else "REASSESS")

    print(f"Revision-consistent: {sum(results.values())}/{len(results)}")
    sys_status = 0 if all(results.values()) else 1
    raise SystemExit(sys_status)
