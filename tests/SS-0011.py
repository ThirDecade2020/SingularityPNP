import sys
import json
from copy import deepcopy
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

from research.validate_dependencies import validate

registry = json.loads(
    (root / "research/dependencies.json").read_text()
)

assert all(validate(registry, root).values())
print("PASS: Baseline consistency")

changed = deepcopy(registry)
changed["SL-0004"]["revision"] = "0" * 64

results = validate(changed, root)
assert {k for k, v in results.items() if not v} == {
    "SL-0004", "SL-0005", "SL-0007",
    "SL-0008", "SL-0009", "SL-0010"
}
print("PASS: Transitive invalidation")
print("PASS: Unaffected claims preserved")

alternative = deepcopy(changed)
alternative["SL-0007"]["derivations"].append([])
assert validate(alternative, root)["SL-0009"]
print("PASS: Synthetic alternative path")

circular = deepcopy(registry)
circular["SL-0001"]["derivations"] = [[{
    "claim": "SL-0009",
    "revision": registry["SL-0009"]["revision"]
}]]

try:
    validate(circular, root)
except ValueError as error:
    assert "Circular dependency" in str(error)
    print("PASS: Circular dependency rejected")
else:
    raise AssertionError("Circular dependency accepted")

print("PASS: All five structural checks")
