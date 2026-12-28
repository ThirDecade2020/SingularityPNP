import hashlib
import json
import re
from pathlib import Path
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = set(json.loads(
    (ROOT / "research/contribution-template.json").read_text()
))
CATEGORIES = {
    "mathematical", "experimental", "organizational",
    "verification methodology"
}

def validate(record):
    errors = []
    missing = REQUIRED - set(record)
    if missing:
        errors.append(f"Missing fields: {sorted(missing)}")

    for field in ("id", "proposer", "source_argument", "status"):
        if not isinstance(record.get(field), str) or not record[field].strip():
            errors.append(f"Invalid {field}")

    url = record.get("source_url")
    if not isinstance(url, str) or urlparse(url).scheme != "https":
        errors.append("Invalid source URL")

    if record.get("category") not in CATEGORIES:
        errors.append("Unrecognized contribution category")

    for item in record.get("implementation_revisions", []):
        file = ROOT / item["file"]
        if not file.is_file():
            errors.append(f"Missing implementation: {file}")
        elif hashlib.sha256(file.read_bytes()).hexdigest() != item["sha256"]:
            errors.append(f"Revision mismatch: {file}")

    for filename in record.get("evidence", []):
        if not (ROOT / filename).is_file():
            errors.append(f"Missing evidence: {filename}")

    for verification in record.get("verification_records", []):
        if verification.get("independent") is True:
            if verification.get("verifier") == record.get("proposer"):
                errors.append("Proposer cannot independently verify own work")

    return errors

if __name__ == "__main__":
    records = sorted((ROOT / "research/contributions").glob("*.json"))
    failures = 0
    for path in records:
        errors = validate(json.loads(path.read_text()))
        print(f"{path.stem}: {'PASS' if not errors else 'FAIL'}")
        for error in errors:
            print(f"  {error}")
        failures += bool(errors)

    print(f"Validated: {len(records) - failures}/{len(records)}")
    raise SystemExit(bool(failures))
