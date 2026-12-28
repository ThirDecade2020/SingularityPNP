import json
import hashlib
from pathlib import Path
from datetime import datetime

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = set(json.loads(
    (ROOT / "research/ledger-template.json").read_text()
))

def validate(record):
    errors = []

    if REQUIRED - record.keys():
        return ["Missing required ledger fields"]

    for field in ("id", "claim", "status"):
        if not isinstance(record[field], str) or not record[field].strip():
            errors.append(f"Invalid {field}")

    if not record["authors"]:
        errors.append("Missing authorship")

    for field in ("created_at", "updated_at"):
        try:
            timestamp = datetime.fromisoformat(record[field])
            if timestamp.tzinfo is None:
                raise ValueError
        except (ValueError, TypeError):
            errors.append(f"Invalid timestamp: {field}")

    evidence_hashes = set()

    for filename in record["evidence"]:
        file = ROOT / filename
        if not file.is_file():
            errors.append(f"Missing evidence: {filename}")
        else:
            evidence_hashes.add(
                hashlib.sha256(file.read_bytes()).hexdigest()
            )

    if record["revision"] not in evidence_hashes:
        errors.append("Unmatched research revision")

    for verification in record["verification_records"]:
        for field in ("verifier", "method", "outcome",
                      "evidence", "failure_modes"):
            if not verification.get(field):
                errors.append(f"Missing verification field: {field}")

        if verification.get("evidence") not in record["evidence"]:
            errors.append("Unregistered verification evidence")

        if verification.get("independent") is True:
            if verification.get("verifier") in record["authors"]:
                errors.append("Author self-verification")

    for obligation in record["obligations"]:
        for field in ("task", "owner", "status"):
            if not obligation.get(field):
                errors.append(f"Missing obligation field: {field}")

        if obligation.get("status") == "open":
            if obligation.get("deadline") is None:
                errors.append("Unscheduled open obligation")

    return errors

if __name__ == "__main__":
    records = sorted((ROOT / "research/ledger").glob("*.json"))
    failures = 0

    for path in records:
        errors = validate(json.loads(path.read_text()))
        print(f"{path.stem}: {'PASS' if not errors else 'REVIEW'}")
        for error in errors:
            print(f"  {error}")
        failures += bool(errors)

    print(f"Validated: {len(records)-failures}/{len(records)}")
    raise SystemExit(bool(failures) or not records)
