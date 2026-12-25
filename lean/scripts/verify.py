"""Build the Lean package, audit declarations, and compare the manuscript and data."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

PACKAGE = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd, cwd=PACKAGE, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE if capture else None)
    if result.returncode:
        if capture:
            print(result.stdout, file=sys.stderr)
        raise SystemExit(result.returncode)
    return result.stdout


def audit():
    src = (PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    expected = set(re.findall(r"^#print axioms (\S+)", src, re.M))
    required = {"Paper57.Stage4.main", "Paper57.Stage4.mem_S_iff",
                "Paper57.Stage4.claimed_subset_S", "Paper57.Stage4.Inputs.toStage3",
                "Paper57.Stage4.Sieve.records37_of", "Paper57.Stage4.Sieve.records41_of",
                "Paper57.Stage4.Sieve.records43_of", "Paper57.Stage4.Geom.tcModel_link",
                "Paper57.Stage3.main", "Paper57.Stage3.claimed_subset_S",
                "Paper57.Stage3.mem_S_iff"}
    if not required <= expected:
        raise SystemExit("Missing a principal statement in Audit.lean")
    output = run("lake", "env", "lean", "Audit.lean", capture=True)
    checked = set(re.findall(r"'([^']+)' does not depend on any axioms", output))
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - STANDARD
        if extra:
            raise SystemExit(f"{name} uses additional axioms: {sorted(extra)}")
        checked.add(name)
    if expected - checked:
        raise SystemExit(f"Missing axiom reports: {sorted(expected - checked)}")
    print(f"All {len(expected)} audited results use only standard Lean axioms.")
    print("The classification takes Stage4.Inputs. The positive inclusion does not.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on the project")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel processes in the optional replay")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    run("lake", "build")
    audit()
    for script in ("compare_tables.py", "check_sources.py", "scan.py"):
        run(sys.executable, "-I", f"scripts/{script}")
    inventory = run(sys.executable, "-I", "scripts/inventory.py", capture=True)
    if inventory != (PACKAGE / "INPUTS.md").read_text(encoding="utf-8"):
        raise SystemExit("INPUTS.md is stale. Regenerate it with scripts/inventory.py.")
    if args.replay:
        run("lake", "env", sys.executable, "-I", "scripts/replay.py", "-j", str(args.jobs))
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
