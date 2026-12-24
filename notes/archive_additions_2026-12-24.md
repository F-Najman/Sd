# Files added to the repository on 24 December 2026

The Lean formalization of the paper (local project `~/paper57-work`, reviews of 23 December 2026) found places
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

## 4. The per-pair logs of the degree-18 non-strangeness computations

The proof of Prop. 4.11 uses `lem:nonstrange` for the 615 pairs `(p, n)` (81 primes) of
`degree18/large_order_coverage_verified.json`. The per-pair logs were only in the workspace
(`work/degree18/large_orders/`); `degree19/large_verified.json` records the SHA256 of 555 of them. Added:
`degree18/large_orders/`, with the 615 logs `p{p}_n{n}.log`, their records `p{p}_n{n}.json`, and the batch summaries
`all_results.json` (first batch), `special_results.json` (the 16 characters at `p = 262657`, run with
`large_order_special.m`, see `large_order_special_batch.log`) and `progress.json` (a progress file of the batch), all
copied unchanged. `degree18/verify_large_orders.py` (log: `degree18/verify_large_orders.log`) checks, without
running Magma, that every pair has a complete log (auxiliary prime `q` prime, `q = 1 mod n`, `q` not dividing
`6p(p-1)`; `dim S` equal to the linear complexity on trial 1; `rigorously_verified=true`) and a record with status
`PASS`, and that the 555 hashes of `degree19/large_verified.json` match. 16 records (14 at `p = 130981` and 2 at
`p = 130987`) have no exit code: the launcher was interrupted after the computations had finished, and the records
were rebuilt from the completed logs, as their field `reason` says (they keep the SHA256 of the log, and all 16 logs
are among the 555 whose hashes `degree19/large_verified.json` records). The 8 pairs of
the first batch at 262657 that did not pass are among the 16 characters of the special batch.

Two remarks on these logs.

* The logs show that the runs loaded `work/degree11/large_orders/strange_primes.magma`, whereas `degree18/large_order.m`
  now loads `work/degree18/strange_primes.magma`. The two files are byte-identical today (SHA256 `0ea14c10…`), but the
  version used at the time of the runs cannot be recovered from the logs.
* `screen_character_lean` (in `strange_primes.magma`) takes the starting vector
  `e' = (T_2-1-2chi(2))(T_2-2-chi(2)){0,oo}` of `lem:nonstrange`, and if this vector is `0` it uses `T_3` in place of
  `T_2` in this definition; it then iterates `T_2` on trial 1. The logs do not say which of the two vectors was used.
  This does not matter for `lem:nonstrange`: in both cases `e'` is the image of `{0,oo}` under an element of the Hecke
  algebra and lies in the cuspidal subspace, so if `e', T_2e', ..., T_2^(k-1)e'` are linearly independent, `e'`
  generates the cuspidal subspace as a Hecke module and the projection of `{0,oo}` to every eigenspace is non-zero, as
  in the proof of the lemma.

## 5. The data of the explicit points of Section 3 (`occurrences/README.md`)

* `degree09/realizations/verify_nonic_examples.m` loads `common/data/inputs/vanhoeij_nonic_input.m`, which was not in
  this repository; added as `degree09/common/data/inputs/vanhoeij_nonic_input.m` (a copy of the file of
  <https://github.com/F-Najman/nonic-torsion> at revision `8b895ea`), so the script runs from `degree09/`.
* For `(d, p) = (10, 23)` and `(11, p)` with `p = 11, 13, 17, 19, 23, 29`, the scripts construct the points by
  specializing functions on `X_1(p)`, and the explicit fields and curves are only printed in the logs; the README now
  says so and gives the log lines.
* The data of `(22, 37)` come from `degree22/searched_occurrences.json` (written by `degree22/find_occurrences.py`),
  which the README did not list; they are also written out in `degree22/verify_occurrences.m`.
