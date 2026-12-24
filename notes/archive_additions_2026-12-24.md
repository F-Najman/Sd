# Files added to the repository on 24 December 2026

The Lean formalization of the paper (local project `~/paper57-work`, reviews of 23 December 2026) found three places
where a computation cited in the paper could not be rerun or checked from this repository alone. The missing files
were in the original workspace (`/home/fnajman/Documents/Codex/2026-10-28/on-this-computer-there-are-a/work/`) or
in the Dataverse deposit only. They are added here; nothing else was changed.

## 1. The maps `t` of the formal immersions at the rational cusps in `audit11/`

`audit11/audit_fi.py` reads the parameters of each level (index of `H`, the Hecke operator `T_n`, the prime `q`) from
`FI/FI{N}_export.log`, which were not in the repository. Added: `audit11/FI/FI{N}_export.log` for the 16 levels
37, 41, …, 103, copied from the workspace. They were written on 28 October 2026 just before
`audit11/formal_immersion.json`, which is identical in the workspace and here. For `p = 37` (used in Prop. 5.2):
`index=18` (so `H` is trivial and the curve is `X_1(37)`), `Tn=2`, `q=7`, `killpoly = x + 2`, i.e. `t = (T_2+2)A_7`.

## 2. The per-source results of the Hecke sieve in `audit11/`

`audit11/certify_audit.py` reads `full{n}/sieve.json` for the 16 levels, which were not in the repository. Added, for
each `n` in 37, 41, …, 103: `audit11/full{n}/sieve.json`, `sieve.log`, `matrices.json.gz`, `build.log` and
`stage2.log`, copied from the workspace (written on 28 October 2026; the scripts `build.m` and `stage2.m` in the
workspace are identical to those here). Check: for every level, the number of matrices in `matrices.json.gz`, the
number of non-principal results in `sieve.json` and the dimension agree with `audit11/independent_matrices.json`
(202 matrices in total), and at 37 the exceptions are the sources 1, 5, 12, 13 asserted in `certify_audit.py`.
The units data `full{n}/units_data.m` are not added; `build.m` produces them.

## 3. The formal immersion at the rational cusps for `(d,p) = (22,61)` in `degree22/`

The check `full_cusps61_sharp` (`degree22/check_relative_all.log`, line 12) reads `full_cusps61_sharp_data.m`,
which is produced by `full_cusps61_sharp.m` (`sharp_cotangent_full61.m`) from `full61/units_data.m`. Neither file was
here, and the data file was no longer in the workspace either. Added:

* `degree22/full61/units_data.m`, the `q`-expansions of `X_1(61)` modulo 2 (identical in the 11 folders of the
  workspace that have it; `audit11/full61/build.m` produces it);
* `degree22/full_cusps61_sharp_data.m`, regenerated on 24 December 2026 with Magma V2.30-1 by running
  `full_cusps61_sharp.m` from a copy of the workspace layout (log: `degree22/full_cusps61_sharp_regenerated.log`;
  the 12 operator ranks are those of `degree22/full_cusps61_sharp.log`);
* `degree22/full_cusps61_sharp_profiles_verified.json.gz`, the output of `check_relative_all.py full_cusps61_sharp`
  on it (log: `degree22/check_relative_full_cusps61_sharp_regenerated.log`, which agrees with lines 8–12 of
  `check_relative_all.log` apart from the timings).

The SHA256 hashes of `full61/units_data.m`, of the regenerated `full_cusps61_sharp_data.m` and of the (uncompressed)
regenerated `full_cusps61_sharp_profiles_verified.json` are those recorded for the original files in
`degree22/proof_manifest.json.gz`, so the regenerated files are identical to the original ones.

`full_cusps61_sharp.m` also loads `work/degree22/sources61.m`, but `sharp_cotangent_full61.m` does not use it (it sets
`sd:=0`, and the census sources are only read when `sd` is non-zero). The original file (SHA256 `82c18783…`, in the
Dataverse deposit) is not added. To rerun, any `sources61.m` will do, for example a copy of `audit11/sources61.m`, which
is what was used for the regeneration.
