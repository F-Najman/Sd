# Lean formalization of Theorem 1.1

This directory contains Stage 4 of the formalization of [*Points of prime order on
elliptic curves over number fields of degree 9 to 22*](../paper/main.pdf) by
M. Derickx, F. Najman and M. Stoll. The Lean package is called `Paper57`.

## What is proved

[`Defs.lean`](Paper57/Defs.lean) defines `S d` as the set of primes `p` for
which an elliptic curve over a number field of degree `d` has a point of order
`p`. The set `claimed d` is the corresponding entry in Theorem 1.1.

The principal statements are in [`Paper57.Stage4`](Paper57/Stage4/Main.lean).

| Theorem | Statement for `9 ≤ d ≤ 22` | Additional hypotheses |
|---|---|---|
| `claimed_subset_S` | Every listed prime occurs. | None |
| `mem_S_iff` | `p ∈ S d ↔ p ∈ claimed d` | `Stage4.Inputs` |
| `S_eq_claimed` | `S d = claimed d` | `Stage4.Inputs` |
| `main` | All 14 equalities in Theorem 1.1, written out explicitly. | `Stage4.Inputs` |

**The existence direction is unconditional.** Lean checks [97 explicit examples](Paper57/Stage2/Examples/Ex/)
and uses [base change and the argument of Section 3](Paper57/Stage2/Examples/LowerFull.lean)
to cover [all 188 degree–prime pairs](Paper57/Checks.lean).

**The exclusion direction is conditional.** The proof takes a value of
[`Stage4.Inputs`](Paper57/Stage4/Main.lean). Its three fields `core`, `large`
and `loc` are defined in terms of the structures in [`Final4.lean`](Paper57/Stage4/Final4.lean).
The conversion `Inputs.toStage3` supplies the hypotheses of the
[Stage 3 proof](Paper57/Stage3/Main.lean). The [input index](INPUTS.md) links
the hypotheses to the Lean sources and manuscript. It is generated heuristically.
The Lean types give the precise assumptions.

## What Stage 4 adds

* [The moduli point of a witness](Paper57/Stage4/Geom/ModuliPoint.lean).
  Using [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/0f7badd622bda95ada899548faae284fd15f0cde),
  Lean sends a pair `(E, P)` to a point on the open modular curve `Y₁(p)`
  and proves that its residue degree over ℚ divides the field degree.
  It also describes the [geometric points](Paper57/Stage4/Geom/GeomPoints.lean)
  and proves the [diamond action](Paper57/Stage4/Geom/Diamond.lean) on the
  noncuspidal points.
* [Finiteness](Paper57/Stage4/Kato/Model.lean). The applications of Kato's
  theorem now use a single statement on shared newform data. Kato's theorem
  itself remains an input.
* [The sieve](Paper57/Stage4/Sieve/). Lean proves the
  [non-principality criterion](Paper57/Stage4/Sieve/MultKer.lean) over
  function fields and [checks the certificates](Paper57/Stage4/Sieve/Cert.lean)
  for 971 cases of the multiplication test in Lemma 2.10.

| Level | Single sources | Pairs | Mixed | Total |
|---|---:|---:|---:|---:|
| [37](Paper57/Stage4/Sieve/Records37.lean) | 21 | — | — | 21 |
| [41](Paper57/Stage4/Sieve/Records41.lean) | 433 | 42 | 23 | 498 |
| [43](Paper57/Stage4/Sieve/Records43.lean) | 402 | 43 | 7 | 452 |

For these certificates Lean verifies the matrix assembly and the rank
calculations. The [link to the curve](Paper57/Stage4/Sieve/Link.lean) still
requires that the supplied multiplication tables and evaluation rows describe
the specified sections and divisors. Some exceptional cases at 41 and 43
remain separate computational inputs. See below for an optional independent
regeneration of the certificate files.

Other assumptions include results from the literature, the descriptions of
cusps and quotient curves, specialization and divisor classes in characteristic
two, the geometric interpretation of formal immersion, census completeness
and the remaining sieve computations. Accepting all external computations
would still leave mathematical hypotheses. The package does not construct
a joint instance of `Stage4.Inputs`.

## Building

With [elan](https://github.com/leanprover/elan) installed, run the following
from the repository root.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

[`lean-toolchain`](lean-toolchain) selects Lean 4.37.0-rc1.
The [Lake manifest](lake-manifest.json) pins mathlib, Tau Ceti and the other
dependencies. The cache command downloads precompiled dependencies and is
optional. Some certificate modules are memory intensive. The Lake configuration
sets a 20 GiB limit per compiler process. Use `LEAN_NUM_THREADS=1` on machines
with limited memory. The Lean build requires neither Magma nor Sage.

## Verification

Run the following from `lean/` in a full checkout of the repository, with
Python 3 and its standard library.

```sh
python3 scripts/verify.py
```

This builds the package, checks the axiom reports in [`Audit.lean`](Audit.lean),
compares the Lean data for Theorem 1.1 and Table 4 with the manuscript,
[verifies 195 source file hashes](scripts/check_sources.py), scans for proof
placeholders and checks that the input index is current. To inspect the theorem
statements and axiom reports directly, run `lake env lean Audit.lean`.

The audit permits `propext`, `Classical.choice` and `Quot.sound`.
An explicit hypothesis such as `Stage4.Inputs` is an argument to a theorem
and does not appear in `#print axioms`. File hashes establish the identity of
the source data. They do not certify the underlying mathematics.

For a separate kernel replay of every module under `Paper57/`, run

```sh
python3 scripts/verify.py --replay -j 1
```

The replay can take considerably longer than an incremental build. The `-j`
option controls the number of concurrent `leanchecker` processes.

### Optional regeneration of the Stage 4 sieve

With Magma on `PATH` and a checkout of
[mdmagma at `d1c019c`](https://github.com/nt-lib/mdmagma/tree/d1c019c65e08a1bd5f493a670895c7d4055a0440),
run this from `lean/`, replacing the path with the directory containing
`v2/mdmagma.spec`.

```sh
python3 scripts/sieve/regenerate.py --mdmagma /path/to/mdmagma
```

The [script](scripts/sieve/regenerate.py) runs the [audit scripts](../audit11/)
in a temporary directory, reconstructs the certificates and compares the
generated Lean files byte for byte. It uses [the original census at 37](../audit11/sources37.m)
and the degree-16 censuses at [41](../degree16/sources41.m) and [43](../degree16/sources43.m).
Use `--level 37`, `--level 41` or `--level 43` to check a single level.
The release was tested with Magma V2.30-1. The script sets the Magma seed
to 1 so the choice of basis is reproducible. It checks the hashes of the nine
intermediate files marked `(regenerated)` in the table headers. These files
are unnecessary for Lean verification.

## Provenance

The formalization was developed with Claude Code. Codex prepared and verified
this release. Some source comments refer to development scripts, intermediate
files and logs used to prepare earlier stages. The snapshot includes the
generated Lean certificates and omits the large development logs.
