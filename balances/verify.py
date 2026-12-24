"""One offline check of the reported examples and the release manifest."""
import sys
sys.dont_write_bytecode = True

import hashlib
import json
from pathlib import Path
import calendars
import machines
import service

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so all assertions execute.")
    manifest = ROOT / "SHA256SUMS"
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name in entries or Path(name).name != name:
            raise SystemExit("Unexpected manifest entry")
        entries[name] = digest
    files = {"README.md", "CITATION.cff", "LICENSE", "paper.tex", "paper.pdf",
             "verify.py", "machines.py", "calendars.py", "service.py", "expected.json"}
    if set(entries) != files:
        raise SystemExit("Incomplete manifest")
    for name, digest in entries.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Hash mismatch for {name}")
    expected = json.loads((ROOT / "expected.json").read_text(encoding="utf-8"))
    actual = dict(machines=machines.run(), service=service.run(), calendars=calendars.run())
    # JSON encodes lists and tuples identically.
    if json.loads(json.dumps(actual)) != expected:
        raise SystemExit("Enumeration mismatch")
    print("SHA-256 verified for", len(files), "files")
    for row in actual["service"]["rigid"]:
        print("Length, assignments and unique sorted releases", *row)
    print("Length 14 with one extra slot", actual["service"]["budget_one"])
    print("Scalar widths at n = 8", actual["machines"]["scalar"]["8"])
    print("Joint legality", actual["machines"]["joint"])
    print("Rank checks", actual["machines"]["ranks"])
    print("Cut tables", sum(r[3] for r in actual["service"]["cuts"]))
    c = actual["calendars"]
    print("Calendar and job totals", c["calendars"], c["jobs"])
    print("Length 280 diameters", [x[0] for x in c["pilot"][1]["roles"]])
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
