"""Verify the SHA-256 digests of files in Sd recorded by the Lean project.

The Stage 2 auxiliary Sage calculation at level 37 has moved into this
package. Its original identifier is retained in the Lean provenance table.
The Stage 4 intermediate files marked "regenerated" are reproduced separately
by scripts/sieve/regenerate.py. They are outside this checkout.
"""
from pathlib import Path
import hashlib
import re

package = Path(__file__).resolve().parents[1]
repo = package.parent
aliases = {
    "paper57-work/review/stage2-scratch-A2/x0_37_fibres.sage":
        package / "scripts/x0_37_fibres.sage",
}
# Separate repositories and intermediate files from the proof development.
external = ("SvH_X1N_models/", "nonic-torsion/", "logs/stage2/",
            "scripts/stage2/", "data/stage3/")

# Extract the formats used in generated headers, source lists and Lean pairs.
path = r"([\w./-]+\.[\w.]+)"
digest = r"([0-9a-f]{64})"
formats = (
    rf"`{path}`[ \t]*:?[ \t]*`{digest}`",
    rf'\("{path}",\s*"{digest}"\)',
    rf"\b{path}[ \t]+(?:\(SHA-256 )?{digest}\b",
    rf"archive {path}\n{digest} with",
)
pairs = set()
for file in (package / "Paper57").rglob("*.lean"):
    text = file.read_text(encoding="utf-8")
    for pattern in formats:
        pairs.update(re.findall(pattern, text))
    for sha, name in re.findall(rf"^[ \t]*{digest}[ \t]+{path}[ \t]*$", text, re.M):
        pairs.add((name, sha))

sources = {}
for name, sha in sorted(pairs):
    if name.startswith(external):
        continue
    if name.startswith("Sd/"):
        name = name[3:]
    file = aliases.get(name, repo / name).resolve()
    if repo not in file.parents or not file.is_file():
        raise SystemExit(f"Missing file in Sd: {name}")
    if file in sources and sources[file] != sha:
        raise SystemExit(f"Conflicting digests for {name}")
    sources[file] = sha

for file, expected in sources.items():
    if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Changed file: {file.relative_to(repo)}")
if len(sources) != 195:
    raise SystemExit(f"Expected 195 source digests, found {len(sources)}")
print(f"Verified {len(sources)} source digests.")
