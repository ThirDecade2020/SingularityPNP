import sys
import json
from copy import deepcopy
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

from research.validate_ledger import validate

record = json.loads(
    (root / "research/ledger/SE-0011.json").read_text()
)

assert validate(record) == ["Unscheduled open obligation"] * 3
print("PASS: Unscheduled obligations detected")

bad = deepcopy(record)
bad["revision"] = "0" * 64
assert "Unmatched research revision" in validate(bad)
print("PASS: Invalid revision rejected")

bad = deepcopy(record)
bad["verification_records"][0]["independent"] = True
assert "Author self-verification" in validate(bad)
print("PASS: False independence rejected")

bad = deepcopy(record)
bad["evidence"].append("nonexistent.txt")
assert "Missing evidence: nonexistent.txt" in validate(bad)
print("PASS: Missing evidence rejected")

bad = deepcopy(record)
bad["verification_records"][0]["failure_modes"] = []
assert "Missing verification field: failure_modes" in validate(bad)
print("PASS: Missing failure modes rejected")

print("PASS: All five ledger checks")
