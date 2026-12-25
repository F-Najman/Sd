"""Reproduce the Stage 4 sieve certificates and compare the Lean files byte for byte.

Requires Magma, mdmagma, and a complete Sd checkout. All Magma and Python
outputs go into a temporary directory. The checked-in files are read-only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
REPO = LEAN.parent
ARCHIVE = REPO / "audit11"
TARGET = LEAN / "Paper57/Stage4/Sieve"


def magma_run(work, level, spec, script, marker):
    source_dir = REPO / ("audit11" if level == 37 else "degree16")
    paths = {
        "mdmagma.spec": spec,
        f"sources{level}.m": source_dir / f"sources{level}.m",
        "units_data.m": work / "units_data.m",
        "hecke_jets.m": work / "hecke_jets.m",
    }
    # Restrict substitutions to the file arguments of the two archive scripts.
    text = (ARCHIVE / f"full{level}" / script).read_text(encoding="utf-8")
    used = set()

    def redirect(match):
        value = match[1]
        name = Path(value).name
        if name not in paths:
            if value.startswith("/"):
                raise SystemExit(f"Unexpected absolute path in {script}: {value}")
            return match[0]
        used.add(name)
        new = paths[name].as_posix()
        if any(c in new for c in '"\\\r\n'):
            raise SystemExit(f"Unsupported Magma file name: {new!r}")
        return f'"{new}"'

    text = re.sub(r'"([^"\n]*)"', redirect, text)
    expected = {"mdmagma.spec", "units_data.m"} if script == "build.m" else set(paths)
    if used != expected:
        raise SystemExit(f"Check file arguments in {script} at {level}: {used}")
    # Magma can choose different bases of the same space. Pin its seed in
    # each process so the coordinates match the published certificates.
    (work / script).write_text("SetSeed(1);\n" + text, encoding="utf-8")
    proc = subprocess.run(["magma", "-b", script], cwd=work, text=True,
                          stderr=subprocess.STDOUT, stdout=subprocess.PIPE)
    if proc.returncode or marker not in proc.stdout:
        raise SystemExit(f"Magma failed at {level}, {script}\n{proc.stdout[-2500:]}")


def run(script, level, root, *args, **overrides):
    env = {k: v for k, v in os.environ.items() if not k.startswith("STAGE4_")}
    env.update(overrides)
    result = subprocess.run([sys.executable, "-I", HERE / script, str(level), root, *args],
                            cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f"{script} failed at {level}\n{result.stdout[-2500:]}")


def check_intermediate(level, work, name):
    """Check the intermediate hashes recorded in the published Lean table."""
    table = TARGET / f"L{level}" / "Table.lean"
    source = table.read_text(encoding="utf-8")
    pattern = rf"/full{level}/{re.escape(name)} \(regenerated\)`: `([0-9a-f]{{64}})`"
    match = re.search(pattern, source)
    if not match:
        raise SystemExit(f"Missing digest for {level}/{name} in the Lean source")
    digest = hashlib.sha256((work / name).read_bytes()).hexdigest()
    if digest != match[1]:
        raise SystemExit(f"Different {name} at level {level} (SHA-256 {digest}). "
                         "Check the Magma and mdmagma versions in lean/README.md.")


def check_result(root, level, mode):
    # The archived level-37 run and the degree-16 checks in verify_coverage.py.
    folder = root if mode == "single-source" else root / mode
    report = json.loads((folder / f"full{level}/sieve.json").read_text())
    if level == 37:
        original = json.loads((ARCHIVE / "full37/sieve.json").read_text())
        for data in (report, original):
            data.pop("elapsed", None)
        if report != original:
            raise SystemExit("Level 37 sieve results differ from the archive")
    else:
        expected = []
        if mode == "single-source":
            expected = ([(79, 14, 10)] if level == 41 else
                        [(29, 12, 7), (91, 14, 21), (207, 15, 7), (221, 15, 7)])
        exceptions = [(x["source"], x["degree"], x["orbit"]) for x in report["exceptions"]]
        if exceptions != expected:
            raise SystemExit(f"Unexpected exceptions at {level} ({mode}): {exceptions}")
    count = report["nonprincipal"]
    # source_orbits counts all input orbits, even when the sieve uses a
    # subset of degrees or combines two orbits. Check the tasks actually run.
    tasks = len(report["results"])
    if mode == "single-source" and tasks != report["source_orbits"]:
        raise SystemExit(f"Incomplete single-source run at {level}")
    expected_counts = {37: {"single-source": 21},
                       41: {"single-source": 433, "mixed": 23, "pair": 42},
                       43: {"single-source": 402, "mixed": 7, "pair": 43}}
    if count != expected_counts[level][mode] or count + len(report["exceptions"]) != tasks:
        raise SystemExit(f"Inconsistent source count at {level} ({mode})")
    return count


def regenerate(level, spec, temp):
    print(f"Regenerating the level {level} sieve...", flush=True)
    root = temp / ("audit11" if level == 37 else "d16")
    work = root / f"full{level}"
    work.mkdir(parents=True)
    shutil.copyfile(ARCHIVE / "unit_arithmetic.py", root / "unit_arithmetic.py")
    magma_run(work, level, spec, "build.m", "AUDIT_FULL_MODEL_COMPLETE")
    check_intermediate(level, work, "units_data.m")
    magma_run(work, level, spec, "stage2.m", "AUDIT_ACTUAL_HECKE_JETS_COMPLETE")
    check_intermediate(level, work, "hecke_jets.m")
    jobs = {"single-source": {}}
    if level != 37:
        jobs["mixed"] = dict(STAGE4_ALPHA='{"2":1,"0":-1}' if level == 41 else '{"3":1,"0":-1}',
                             STAGE4_DEGREES="[8,9,10,11]" if level == 41 else "[8,9]",
                             STAGE4_SUFFIX="_mixed")
        jobs["pair"] = dict(STAGE4_PAIRS="16", STAGE4_SUFFIX="_pair")
    count = 0
    for mode, params in jobs.items():
        run("full_sieve_export.py", level, root, **params)
        if mode == "single-source":
            check_intermediate(level, work, "mult_export.json")
        count += check_result(root, level, mode)
        run("gen_lean.py", level, root, mode)
    if count != {37: 21, 41: 498, 43: 452}[level]:
        raise SystemExit(f"Unexpected certificate count at {level}: {count}")
    print(f"Checked {count} certificates at level {level}.", flush=True)

    def digests(folder):
        return {p.relative_to(folder): hashlib.sha256(p.read_bytes()).digest()
                for p in folder.glob(f"L{level}*/*.lean")}

    actual = digests(root / "generated")
    published = digests(TARGET)
    if not published or actual != published:
        changed = sorted(k for k in set(actual) | set(published) if actual.get(k) != published.get(k))
        raise SystemExit(f"Regeneration mismatch at {level}: {changed[:10]}")
    print(f"Level {level} matches all {len(published)} generated Lean files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mdmagma", type=Path, required=True,
                        help="Directory containing v2/mdmagma.spec")
    parser.add_argument("--level", type=int, choices=[37, 41, 43],
                        help="Restrict the comparison to one level")
    args = parser.parse_args()
    spec = args.mdmagma.resolve() / "v2/mdmagma.spec"
    if not spec.is_file():
        parser.error(f"Cannot find {spec}")
    if not shutil.which("magma"):
        parser.error("The magma executable must be on PATH.")
    with tempfile.TemporaryDirectory(prefix="sd-sieve-") as tmp:
        for level in ([args.level] if args.level else [37, 41, 43]):
            regenerate(level, spec, Path(tmp))


if __name__ == "__main__":
    main()
