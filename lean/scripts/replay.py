"""Replay the Lean modules after lake build. Run with lake env python3 scripts/replay.py."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def groups():
    # leanchecker selects a module and all of its descendants. Avoid replaying
    # a subtree twice, and avoid loading the entire library in a single process.
    modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                     for p in (ROOT / "Paper57").rglob("*.lean"))
    if not modules:
        raise SystemExit("No Paper57 modules found")
    targets = {}
    for name in modules:
        parts = name.split(".")
        root = next((".".join(parts[:i]) for i in range(2, len(parts))
                     if ".".join(parts[:i]) in targets), name)
        targets.setdefault(root, set()).add(name)
    return targets


def replay(target, expected):
    proc = subprocess.run(["leanchecker", "-v", target], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=dict(os.environ, LEAN_NUM_THREADS="1"))
    seen = {line.split()[1] for line in proc.stdout.splitlines()
            if line.startswith("replaying ")}
    if proc.returncode or expected - seen:
        missing = ", ".join(sorted(expected - seen))
        raise RuntimeError(f"{target} failed (exit {proc.returncode}), missing {missing}\n{proc.stdout}")
    return len(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel checker processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    targets = groups()
    total = sum(map(len, targets.values()))
    done = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {pool.submit(replay, k, v): k for k, v in targets.items()}
        for future in concurrent.futures.as_completed(running):
            done += future.result()
            print(f"[{done}/{total}] {running[future]}", flush=True)
    print(f"Kernel replay passed for {done} modules under Paper57/")


if __name__ == "__main__":
    main()
