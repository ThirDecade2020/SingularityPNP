import sys
import json
from copy import deepcopy
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

from research.validate_provenance import validate

record = json.loads(
    (root / "research/contributions/SS-0011.json").read_text()
)

assert not validate(record)
print("PASS: Valid provenance")

bad = deepcopy(record)
del bad["proposer"]
assert validate(bad)
print("PASS: Missing attribution rejected")

bad = deepcopy(record)
bad["implementation_revisions"][0]["sha256"] = "0" * 64
assert validate(bad)
print("PASS: Corrupted revision rejected")

bad = deepcopy(record)
bad["evidence"].append("nonexistent-evidence.txt")
assert validate(bad)
print("PASS: Missing evidence rejected")

bad = deepcopy(record)
bad["verification_records"].append({
    "verifier": record["proposer"],
    "independent": True,
    "outcome": "Supported"
})
assert validate(bad)
print("PASS: Proposer self-verification rejected")

print("PASS: All five provenance checks")
