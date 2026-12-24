# Lean formalization of Theorem 1.1

This directory contains Stage 3 of the formalization of [*Points of prime order on
elliptic curves over number fields of degree 9 to 22*](../paper/main.pdf) by
M. Derickx, F. Najman and M. Stoll. The Lean package is called `Paper57`.

## What is proved

[`Defs.lean`](Paper57/Defs.lean) defines `S d` by the existence of an elliptic curve
over a number field of degree `d` with a point of the given prime order.
The set `claimed d` is the corresponding entry in Theorem 1.1.

The principal results are in [`Paper57.Stage3`](Paper57/Stage3/Main.lean).

| Theorem | Statement for `9 ≤ d ≤ 22` | Additional hypotheses |
|---|---|---|
| `claimed_subset_S` | Every listed prime occurs. | None |
| `mem_S_iff` | `p ∈ S d ↔ p ∈ claimed d` | `Stage3.Inputs` |
| `S_eq_claimed` | `S d = claimed d` | `Stage3.Inputs` |
| `main` | All 14 equalities in Theorem 1.1, written out explicitly. | `Stage3.Inputs` |

**The existence direction is unconditional.** Lean checks [97 explicit examples](Paper57/Stage2/Examples/Ex/)
and uses [base change and the argument of Section 3](Paper57/Stage2/Examples/LowerFull.lean)
to cover [all 188 degree–prime pairs](Paper57/Checks.lean).

**The exclusion direction is conditional.** The proof takes a value of
[`Stage3.Inputs`](Paper57/Stage3/Main.lean). Its fields supply results from the
literature, mathematical statements about modular curves and their reduction,
and remaining computational evidence. For instance, they include applications
of Mazur's theorem, gonality bounds and results on Jacobians, as well as facts
about the closed points used in the sieve. Even if one accepts all the external
computations, some mathematical hypotheses remain.

For an example of the distinction, consider degree 22 and prime 61.
[`FI61s.lean`](Paper57/Stage3/Cert3/FI61s.lean) proves linear independence
for the explicit vectors for every choice of multiplicities at 30 cusps
with sum 22. In [`Ident61s.lean`](Paper57/Stage3/Cert3/Ident61s.lean),
the implication from this independence to formal immersion for the geometric
map is a hypothesis.

## Reading the proof

* Start with [`Main.lean`](Paper57/Stage3/Main.lean) and follow the three fields
  `core`, `large` and `loc` into [`Final.lean`](Paper57/Stage3/Final.lean).
  Sections 4–6 share the same models of the curves and their reductions.
* [`Lemmas/`](Paper57/Stage3/Lemmas/) contains proofs of individual steps of
  the argument. [`Cert/`](Paper57/Stage3/Cert/), [`Cert2/`](Paper57/Stage3/Cert2/)
  and [`Cert3/`](Paper57/Stage3/Cert3/) contain finite calculations checked by Lean.
* [The input index](INPUTS.md) links the structures to their source files and
  to the manuscript. It is generated heuristically. The Lean types give the
  precise hypotheses.

## Building

With [elan](https://github.com/leanprover/elan) installed, run the following
from the repository root.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

[`lean-toolchain`](lean-toolchain) selects Lean 4.37.0-rc1.
The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies.
The cache command downloads precompiled dependencies and can be omitted
if you prefer to build them locally. Some certificates are memory intensive.
The package sets a 20 GiB limit per Lean process. Use `LEAN_NUM_THREADS=1`
on machines with limited memory. The Lean build requires neither Magma nor Sage.

## Verification

Run the following from `lean/` in a full checkout of the repository, with Python 3
and its standard library.

```sh
python3 scripts/verify.py
```

This builds the package, checks the axiom reports for the declarations in
[`Audit.lean`](Audit.lean), compares the Lean data for Theorem 1.1 and Table 4
with the manuscript, [verifies 185 source file hashes](scripts/check_sources.py)
recorded in the Lean sources, scans for placeholders and checks that the input index is current.
To inspect the principal statements and axiom reports directly, run
`lake env lean Audit.lean`.

The audit permits `propext`, `Classical.choice` and `Quot.sound`.
An explicit hypothesis such as `Stage3.Inputs` is an argument to a theorem
and does not appear in `#print axioms`. The hash checks establish file identity.
They do not rerun or certify the underlying computations.

For a separate kernel replay of every module under `Paper57/`, run

```sh
python3 scripts/verify.py --replay -j 1
```

The replay can take considerably longer than an incremental build. The `-j`
option controls the number of concurrent `leanchecker` processes.

## Provenance

The formalization was developed with Claude Code. Codex prepared and verified
this release.

This source snapshot includes the generated Lean certificates. Some source
comments record the names of development scripts, intermediate files and logs
used to prepare them. Those files are unnecessary for building or replaying the
Lean proofs and are omitted here.
