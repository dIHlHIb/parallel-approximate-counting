"""Recompute the finite evidence. No downloads or third-party Python packages."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "expected"
PROGRAMS = ROOT / "computations"


def run(name):
    return subprocess.run([sys.executable, "-E", "-B", "-s", str(PROGRAMS / (name + ".py"))],
                          cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def numbers(core):
    tasks = ["check", "attacks", "lower"]
    if not core:
        tasks.extend(["extensions", "general", "regimes"])
    for name in tasks:
        expected = "results" if name == "check" else name
        data = json.loads(run(name))
        require(data == json.loads((DATA / (expected + ".json")).read_text()),
                f"{name} disagrees with the archived values")
        print(name, json.dumps(data.get("checks", data), sort_keys=True), flush=True)
    records = [json.loads(s) for s in run("backward").splitlines()]
    archived = [json.loads(s) for s in (DATA / "exact.jsonl").read_text().splitlines()]
    require(records == archived, "Inverse search changed")
    chosen = [r for r in records if r["certificate"]]
    require([r["n"] for r in chosen] == list(range(1, 10)), "Incomplete table")
    summary = run("rectangle_check")
    rows = [list(map(int, line.split()[1:])) for line in summary.splitlines()
            if line.startswith("literal ")]
    require(rows == [[r["n"], r["width"], 4**r["n"], 2*r["n"]//3] for r in chosen],
            "Independent literal check disagrees")
    require(sum(row[2] for row in rows) == 349524, "Incomplete word check")
    print("\nIndependent checks (length, width, words, attained diameter)")
    print(summary, end="")
    print("Minimum widths for lengths 1 to 9:", *[r["width"] for r in chosen])
    print("All 349,524 words checked.", flush=True)


def lean(core):
    modules = {"Core": 5, "Semantics": 4, "Packing": 8, "Upper": 4,
               "Two": 1, "Grid": 4}
    if not core:
        modules["Extensions"] = 6
    exe = os.environ.get("LEAN", "lean")
    folder = ROOT / "lean"
    with TemporaryDirectory(dir=ROOT) as work:
        env = dict(os.environ, LEAN_PATH=work, TMPDIR=work)
        version = subprocess.check_output([exe, "--version"], env=env, text=True, cwd=folder)
        require("version 4.19.0" in version, "Use Lean 4.19.0 for these checks")
        declarations = set()
        for name, count in modules.items():
            source = folder / (name + ".lean")
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source.read_text()),
                    f"Unapproved declaration or proof shortcut in {name}")
            cmd = [exe, "-j1", "-DwarningAsError=true", "-o",
                   str(Path(work) / (name + ".olean")), source.name]
            lines = subprocess.check_output(cmd, env=env, text=True, cwd=folder).splitlines()
            require(len(lines) == count, f"Unexpected output from {name}")
            for line in lines:
                report = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
                require(report and set(report[2].split(", ")) <=
                        {"propext", "Quot.sound", "Classical.choice"}, line)
                declarations.add(report[1])
            print(name, "checked", flush=True)
        require(len(declarations) == sum(modules.values()), "Repeated declaration")
        print(len(declarations), "Lean dependency reports checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also check the formal lemmas")
    parser.add_argument("--core", action="store_true", help="omit checks specific to Parts II and III")
    args = parser.parse_args()
    numbers(args.core)
    if args.lean:
        lean(args.core)
