import Paper57.Defs
import Mathlib.Data.Set.Card

/-!
# Paper 57, Stage 1: the local exclusion (Sections 5 and 6)

Derickx, Najman and Stoll, *Points of prime order on elliptic curves over number fields of degree 9
to 22*, manuscript `Overleaf manuscript` at commit `c179ab2`, `sections/05_local.tex` and
`sections/06_exceptions.tex` (and `sections/02_notation.tex`, `\label{sec:trace}`).

Target: `local_exclusion : IsLocal d p → p ∉ S d`, i.e. no pair `(d, p)` of Table 4
(`\label{table:local}`) occurs.

## The model (`LocalModel`)

For each prime `p` there is a type `Pt p` of the closed points of `X₁(p)_{𝔽₂}` *other than the
`𝔽₂`-rational cusps*. Each such closed point has a `kind` (ordinary, supersingular, non-rational
cusp) and a degree `deg` over `𝔽₂`. The reduction map
`Z : PointOfOrder d p → Multiset (Pt p)` sends a witness `w = (K, E, P)` to the part `Z` of the
reduction `D̄ = Z + C'` modulo `2` of the trace divisor `D` of `(E, P)` which is supported off the
`𝔽₂`-rational cusps (the paper's `Z`, `sec:trace`). The *same* map `Z` is used by the sieve and by
every Section 6 proposition.

The exceptional ordinary closed points of Table 7 (`\label{table:exceptions}`, described in
Section 6) are data fields `O6_37, …, O8_113 : Set (Pt p)`; the supersingular points and
non-rational cusps (Table 5, `\label{table:nonordinary}`) are referred to by kind and degree
(`SS p n`, `NC p n`).

## The inputs (`LocalInputs`)

Every field carries a category tag:
* (E) external theorem; (O) outstanding original theory of the paper (a proposition whose proof
  is in the paper but not formalized); (M) arithmetic / model comparison (the link between the
  abstract model and actual reductions); (F) finite computational evidence (census, sieve).

`LocalCensus M` records the intended properties of the model (degrees and numbers of the named
exceptional points, the census of Table 5, `deg Z ≤ d`). It is not an assumption of
`local_exclusion` or of `Paper57.main`.

## What is proved here

* `prop_sieve` (`prop:sieve`): `Z` is one of the divisors of Table 7 for `(d, p)`, from
  `hecke_sieve` (which is `prop:sieve` with `Z = 0` allowed) together with `prop_cusps`
  (`prop:cusps`, `Z ≠ 0` in its range); Lean checks that `0` is listed in Table 7 at every pair of
  Table 4 outside the range of `prop:cusps` (`table7_zero`).
* `prop_nonordinary` (`prop:nonordinary`), from its stabiliser step `nonordinary_stab` and from
  `nonordinary_Y`, which is `prop:nonordinary` itself at `(9,73)`, `(18,73)`, `(22,89)` (the paper
  proves these cases with `lem:Y73` and `lem:Y89`); with the divisibility check "`ord ⟨2⟩ ∣ d` only
  for `(9,73)`, `(18,73)`, `(22,89)`" done in Lean, it is derived for the other 55 of the 58 pairs
  in its range.
* `local_exclusion` for all 160 pairs of Table 4.
* Consistency checks (Section 7 of this file): the Table 4 degree columns of each prime, the
  degree ranges of the Table 7 rows and of the Section 6 propositions against them, the orders in
  `Δ(p)` of the diamond operators named in the paper, and the cusp/supersingular degrees of
  Table 5 against the order of `⟨2⟩`.
-/

namespace Paper57

/-! ## 1. The typed model of the reductions -/

/-- The kind of a closed point of `X₁(p)_{𝔽₂}` which is not an `𝔽₂`-rational cusp: an ordinary
point (`j ≠ 0`), a supersingular point (`j = 0`), or a non-rational cusp (`sec:census`). -/
inductive Kind
  | ordinary
  | supersingular
  | nonRationalCusp
  deriving DecidableEq, Repr

/-- The typed model of the reductions modulo `2` (Sections 2.2 and 5).

* `Pt p`: the closed points of `X₁(p)_{𝔽₂}` other than the `𝔽₂`-rational cusps.
* `kind x`, `deg x`: the kind and the degree `[𝔽₂(x) : 𝔽₂]` of the closed point `x`.
* `Z w`: for a witness `w` (a number field `K` of degree `d`, `E/K`, `P ∈ E(K)` of order `p`), the
  part `Z` of the reduction `D̄ = Z + C'` of the trace divisor `D = ∑_σ σ(E, P)` off the
  `𝔽₂`-rational cusps (`sec:trace`), as a multiset of closed points (with multiplicities).
* The exceptional ordinary closed points of Table 7, as described in Section 6:
  - `O6_37`: the `3` ordinary closed points of degree `6` on `X₁(37)_{𝔽₂}` fixed by `⟨8⟩`
    (proof of `prop:37`);
  - `O9_37`: the `2` ordinary closed points of degree `9` on `X₁(37)_{𝔽₂}` fixed by `⟨4⟩` (of the
    `38` ordinary closed points of degree `9`; proof of `prop:37`);
  - `O10a_37`: the orbit of ordinary closed points of degree `10` on `X₁(37)_{𝔽₂}` fixed by
    `⟨6⟩` (first of the "two orbits of `O₁₀`");
  - `O10b_37`: the orbit of ordinary closed points of degree `10` on `X₁(37)_{𝔽₂}` which are the
    reductions of the degree-`10` closed points in the supports of the trace `S` of the point of
    order `37` of Section 3 and of its images under `Δ(37)` (second orbit);
  - `O14_41`: the `10` ordinary closed points of degree `14` on `X₁(41)_{𝔽₂}` which are the
    reductions of the closed points of degree `14` in the supports of the trace of the explicit
    degree-`14` point on `X₁(41)` and of its images under `Δ(41)` (`prop:41`);
  - `O12_43`: the ordinary closed points of degree `12` on `X₁(43)_{𝔽₂}` of Table 7 (the
    reductions of points of degree `12` on `X₁(43)`, fixed by `⟨37⟩`; `prop:43`);
  - `O14_43`: the `21` ordinary closed points of degree `14` on `X₁(43)_{𝔽₂}` which are the
    reductions of the degree-`14` closed points in the supports of the trace of van Hoeij's point of
    degree `14` on `X₁(43)` and of its images under `Δ(43)` (`prop:43`);
  - `O15_43`: the union of the two orbits of ordinary closed points of degree `15` on
    `X₁(43)_{𝔽₂}` of Table 7, fixed by `⟨37⟩` (`prop:43`);
  - `O20_61`: the `6` ordinary closed points of degree `20` on `X₁(61)_{𝔽₂}` of Table 7, which
    form one orbit of `Δ(61)` and are pullbacks from `X₁(61)/⟨3⟩` (`prop:61`);
  - `O8_113`: the `7` ordinary closed points of degree `8` on `X₁(113)_{𝔽₂}` fixed by `⟨40⟩`
    (`prop:113`).

  All these sets are unions of `Δ(p)`-orbits, so Table 7, which the paper lists "up to the action
  of `Δ(p)`", is read without that proviso. -/
structure LocalModel : Type 1 where
  /-- the closed points of `X₁(p)_{𝔽₂}` other than the `𝔽₂`-rational cusps -/
  Pt : ℕ → Type
  /-- ordinary / supersingular / non-rational cusp -/
  kind : {p : ℕ} → Pt p → Kind
  /-- the degree of the closed point over `𝔽₂` -/
  deg : {p : ℕ} → Pt p → ℕ
  /-- the reduction `Z` of the trace divisor of a witness, off the `𝔽₂`-rational cusps -/
  Z : {d p : ℕ} → PointOfOrder d p → Multiset (Pt p)
  /-- `O₆` at `37` -/
  O6_37 : Set (Pt 37)
  /-- `O₉` at `37` -/
  O9_37 : Set (Pt 37)
  /-- the first orbit of `O₁₀` at `37` (fixed by `⟨6⟩`) -/
  O10a_37 : Set (Pt 37)
  /-- the second orbit of `O₁₀` at `37` (reductions of the degree-`10` points of Section 3) -/
  O10b_37 : Set (Pt 37)
  /-- `O₁₄` at `41` -/
  O14_41 : Set (Pt 41)
  /-- `O₁₂` at `43` -/
  O12_43 : Set (Pt 43)
  /-- `O₁₄` at `43` -/
  O14_43 : Set (Pt 43)
  /-- the two orbits of `O₁₅` at `43` -/
  O15_43 : Set (Pt 43)
  /-- `O₂₀` at `61` -/
  O20_61 : Set (Pt 61)
  /-- `O₈` at `113` (the `7` closed points fixed by `⟨40⟩`) -/
  O8_113 : Set (Pt 113)

/-- `Z` is a single closed point of `A` (with multiplicity `1`), e.g. "`Z = O₁₄`". -/
def IsOne {α : Type*} (A : Set α) (Z : Multiset α) : Prop := ∃ x ∈ A, Z = {x}

/-- `Z = x + y` with `x ∈ A` and `y ∈ B` (possibly `x = y`), e.g. "`Z = 2SS₇`" (`A = B`) or
"`Z = O₈ + SS₇`". -/
def IsPair {α : Type*} (A B : Set α) (Z : Multiset α) : Prop := ∃ x ∈ A, ∃ y ∈ B, Z = {x, y}

/-- Table 5 (`\label{table:nonordinary}`): for each prime, the supersingular points (`SS_n`) and
non-rational cusps (`NC_n`) of degree at most `22` on `X₁(p)_{𝔽₂}` in the relevant range of `d`,
as `(kind, degree, number of closed points if stated in the table)`. -/
def table5 : ℕ → List (Kind × ℕ × Option ℕ)
  | 37 => [(.supersingular, 9, some 1)]
  | 41 => [(.supersingular, 5, some 2), (.nonRationalCusp, 10, some 2)]
  | 43 => [(.supersingular, 7, some 3), (.supersingular, 14, none), (.nonRationalCusp, 7, some 3)]
  | 53 => [(.supersingular, 13, some 1)]
  | 61 => [(.supersingular, 15, some 1), (.supersingular, 20, none)]
  | 73 => [(.supersingular, 6, none), (.supersingular, 18, none), (.nonRationalCusp, 9, none)]
  | 89 => [(.supersingular, 22, none), (.nonRationalCusp, 11, none)]
  | 97 => [(.supersingular, 16, some 2)]
  | 109 => [(.supersingular, 9, some 3), (.supersingular, 12, some 3),
      (.nonRationalCusp, 18, some 3)]
  | 113 => [(.supersingular, 7, some 4), (.nonRationalCusp, 14, some 4)]
  | _ => []

/-- The `(kind, degree)` pairs of Table 5 at `p`. -/
def table5Types (p : ℕ) : List (Kind × ℕ) := (table5 p).map fun t => (t.1, t.2.1)

/-- `⟨a⟩` has order exactly `k` in `Δ(p) = (ℤ/pℤ)^×/{±1}`: `k` is the least positive integer
with `a^k ≡ ±1 (mod p)`. -/
def IsDiamondOrder (p a k : ℕ) : Prop :=
  0 < k ∧ (a ^ k % p = 1 ∨ a ^ k % p = p - 1) ∧
    ∀ j < k, 0 < j → a ^ j % p ≠ 1 ∧ a ^ j % p ≠ p - 1

instance (p a k : ℕ) : Decidable (IsDiamondOrder p a k) := by
  unfold IsDiamondOrder; infer_instance

namespace LocalModel

variable (M : LocalModel)

/-- The closed points of a given kind and degree. -/
def pts (p : ℕ) (k : Kind) (n : ℕ) : Set (M.Pt p) := {x | M.kind x = k ∧ M.deg x = n}

/-- The supersingular closed points of degree `n` (`SS_n`). -/
def SS (p n : ℕ) : Set (M.Pt p) := M.pts p .supersingular n

/-- The non-rational cusps of degree `n` (`NC_n`). -/
def NC (p n : ℕ) : Set (M.Pt p) := M.pts p .nonRationalCusp n

/-- "`Z` is a sum of points of the given kinds and degrees, including `0`": every point of the
support of `Z` has one of the listed `(kind, degree)`. -/
def IsSumOf {p : ℕ} (types : List (Kind × ℕ)) (Z : Multiset (M.Pt p)) : Prop :=
  ∀ x ∈ Z, (M.kind x, M.deg x) ∈ types

/-- The support of `Z` contains an ordinary point. -/
def HasOrdinary {p : ℕ} (Z : Multiset (M.Pt p)) : Prop := ∃ x ∈ Z, M.kind x = .ordinary

/-- The divisors listed for `43` in Table 7 in the row with `d = 16` only:
`O₁₄, O₁₅, SS₁₄, 2SS₇, 2NC₇, SS₇ + NC₇`. -/
def rest43 (Z : Multiset (M.Pt 43)) : Prop :=
  IsOne M.O14_43 Z ∨ IsOne M.O15_43 Z ∨ IsOne (M.SS 43 14) Z ∨
    IsPair (M.SS 43 7) (M.SS 43 7) Z ∨ IsPair (M.NC 43 7) (M.NC 43 7) Z ∨
    IsPair (M.SS 43 7) (M.NC 43 7) Z

/-- All the divisors listed for `43` in Table 7: `O₁₂` and `rest43`. -/
def entries43 (Z : Multiset (M.Pt 43)) : Prop := IsOne M.O12_43 Z ∨ M.rest43 Z

/-- The divisors of the second row for `113` in Table 7: `O₈, 2O₈, O₈ + SS₇, O₈ + NC₁₄`. -/
def entries113 (Z : Multiset (M.Pt 113)) : Prop :=
  IsOne M.O8_113 Z ∨ IsPair M.O8_113 M.O8_113 Z ∨ IsPair M.O8_113 (M.SS 113 7) Z ∨
    IsPair M.O8_113 (M.NC 113 14) Z

/-- Table 7 (`\label{table:exceptions}`): `M.table7 d p Z` says that `Z` is one of the divisors
listed for `p` in a row of Table 7 whose degree range contains `d`. Rows, in the order of the
paper:

| `p` | `Z` | `d` |
|---|---|---|
| 37 | `O₆`, `O₉`, `SS₉` | 9, 11 |
| 37 | two orbits of `O₁₀` | 11 |
| 41 | `O₁₄` | 15, 16 |
| 43 | `O₁₂` | 13, 16 |
| 43 | `O₁₄`, `O₁₅`, `SS₁₄`, `2SS₇`, `2NC₇`, `SS₇+NC₇` | 16 |
| 53 | `0`, `SS₁₃` | 9–21 |
| 61 | `SS₁₅` | 15–19, 21, 22 |
| 61 | `SS₂₀`, `O₂₀` | 21, 22 |
| 73 | sums of `SS₆`, `SS₁₈`, `NC₉`, including `0` | 9–22 |
| 79 | `0` | 11–22 |
| 83 | `0` | 12–22 |
| 89 | sums of `SS₂₂`, `NC₁₁`, including `0` | 14–22 |
| 97 | `SS₁₆` | 16–22 |
| 103 | `0` | 18–22 |
| 107 | `0` | 20–22 |
| 109 | sums of `SS₉`, `SS₁₂`, `NC₁₈`, including `0` | 20–22 |
| 113 | sums of `SS₇`, `NC₁₄`, including `0` | 22 |
| 113 | `O₈`, `2O₈`, `O₈+SS₇`, `O₈+NC₁₄` | 22 |

There is no row for `47, 59, 67, 71, 101`. The "sums of …" rows use the `(kind, degree)` pairs of
Table 5 at `p` (`table5Types`). -/
def table7 (d : ℕ) : (p : ℕ) → Multiset (M.Pt p) → Prop
  | 37 => fun Z =>
      ((d = 9 ∨ d = 11) ∧ (IsOne M.O6_37 Z ∨ IsOne M.O9_37 Z ∨ IsOne (M.SS 37 9) Z)) ∨
      (d = 11 ∧ (IsOne M.O10a_37 Z ∨ IsOne M.O10b_37 Z))
  | 41 => fun Z => (d = 15 ∨ d = 16) ∧ IsOne M.O14_41 Z
  | 43 => fun Z => ((d = 13 ∨ d = 16) ∧ IsOne M.O12_43 Z) ∨ (d = 16 ∧ M.rest43 Z)
  | 53 => fun Z => (9 ≤ d ∧ d ≤ 21) ∧ (Z = 0 ∨ IsOne (M.SS 53 13) Z)
  | 61 => fun Z =>
      ((15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) ∧ IsOne (M.SS 61 15) Z) ∨
      ((d = 21 ∨ d = 22) ∧ (IsOne (M.SS 61 20) Z ∨ IsOne M.O20_61 Z))
  | 73 => fun Z => (9 ≤ d ∧ d ≤ 22) ∧ M.IsSumOf (table5Types 73) Z
  | 79 => fun Z => (11 ≤ d ∧ d ≤ 22) ∧ Z = 0
  | 83 => fun Z => (12 ≤ d ∧ d ≤ 22) ∧ Z = 0
  | 89 => fun Z => (14 ≤ d ∧ d ≤ 22) ∧ M.IsSumOf (table5Types 89) Z
  | 97 => fun Z => (16 ≤ d ∧ d ≤ 22) ∧ IsOne (M.SS 97 16) Z
  | 103 => fun Z => (18 ≤ d ∧ d ≤ 22) ∧ Z = 0
  | 107 => fun Z => (20 ≤ d ∧ d ≤ 22) ∧ Z = 0
  | 109 => fun Z => (20 ≤ d ∧ d ≤ 22) ∧ M.IsSumOf (table5Types 109) Z
  | 113 => fun Z => (d = 22 ∧ M.IsSumOf (table5Types 113) Z) ∨ (d = 22 ∧ M.entries113 Z)
  | _ => fun _ => False

end LocalModel

/-! ## 2. The inputs -/

/-- The hypotheses of the local method (Sections 5 and 6), on top of a model `M`.

The model `M` is uninterpreted data: nothing in Lean links `M.Z` to actual reductions modulo `2`,
so the fields have their mathematical content only for the intended model, and `LocalInputs` as a
whole is equivalent to its conclusion (for a model with `Z = 0` the witness-quantified fields hold
exactly when no pair of Table 4 occurs). What `local_exclusion` checks is that the exclusions
stated in Sections 5 and 6 cover all 160 pairs of Table 4 with the right degree ranges. The link
between `M.Z` and the reduction of the trace divisor is an open (M) obligation (Stage 2); the
intended properties of the model are recorded separately in `LocalCensus`.

Categories: (E) external theorem, (O) original theory of this paper (not formalized here),
(M) model comparison, (F) finite computational evidence. -/
structure LocalInputs : Type 1 where
  /-- The model: closed points, kinds, degrees, the reduction map `Z`, the exceptional sets. -/
  M : LocalModel
  -- Section 5
  /-- (O; uses (E) `lem:finite`, `prop:gonality`, `lem:torsion`, `lem:closed`, `lem:stab`,
  `lem:fi` and (F) the formal-immersion computations of `formal_immersion.json`)
  `prop:cusps`: for a pair `(d, p)` of Table 4 with `p ≤ 71` and `p ≠ 53`, or with
  `p ∈ {97, 101}`, the reduction `Z` of the trace divisor of a point of order `p` over a number
  field of degree `d` is non-zero. -/
  prop_cusps : ∀ {d p : ℕ}, IsLocal d p → ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101) →
    ∀ w : PointOfOrder d p, M.Z w ≠ 0
  /-- (M+O+F: the census of the actual reduction (M), (O) `lem:hecke`, `lem:frob2`, `lem:mult`, and
  (F) the census `sec:census` and the Hecke-sieve computations) the Hecke-sieve computations in the proof of `prop:sieve` (`full_sieve.py`, `pair_sieve.py`,
  `mixed_sieve.py`, `generic113_mixed_sieve.py`, `cusp43.m`): for every pair `(d, p)` of Table 4
  and every possibility for `Z` given by the census other than `0` and the non-zero divisors of
  Table 7 for `(d, p)`, `α A_q Z` is not principal; with `lem:hecke` this gives: `Z = 0`, or `Z`
  is one of the divisors listed for `p` in Table 7 in a row containing `d`. -/
  hecke_sieve : ∀ {d p : ℕ}, IsLocal d p → ∀ w : PointOfOrder d p,
    M.Z w = 0 ∨ M.table7 d p (M.Z w)
  -- Section 6
  /-- (O; uses (F) `audit11/stabilizers.m`, `decic37_jets.m`, (E) [MSD]) `prop:37`:
  `37 ∉ S(9)` and `37 ∉ S(11)`. (Stated in the paper as a direct exclusion.) -/
  prop_37 : 37 ∉ S 9 ∧ 37 ∉ S 11
  /-- (O; uses (F) `known41_lifting.m`, (E) `lem:finite`, `prop:gonality`) `prop:41`: for
  `d ∈ {15, 16}` and a point of order `41` over a number field of degree `d`, `Z ≠ O₁₄`. -/
  prop_41 : ∀ {d : ℕ}, (d = 15 ∨ d = 16) → ∀ w : PointOfOrder d 41, ¬ IsOne M.O14_41 (M.Z w)
  /-- (O; uses (F) `stabilizers.m`, `lift43_14.m`, `known43_cot.m`) `prop:43`: for `d ∈ {13, 16}`
  and a point of order `43` over a number field of degree `d`, `Z` is not one of the divisors
  listed for `43` in Table 7 (`O₁₂, O₁₄, O₁₅, SS₁₄, 2SS₇, 2NC₇, SS₇ + NC₇`), all rows. -/
  prop_43 : ∀ {d : ℕ}, (d = 13 ∨ d = 16) → ∀ w : PointOfOrder d 43, ¬ M.entries43 (M.Z w)
  /-- (O; uses (F) `verify53_q3.py`, (E) Mazur) `prop:53`: for `9 ≤ d ≤ 21` and a point of order
  `53` over a number field of degree `d`, `Z ∉ {0, SS₁₃}`. -/
  prop_53 : ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
    M.Z w ≠ 0 ∧ ¬ IsOne (M.SS 53 13) (M.Z w)
  /-- (O; uses (F) `verify_reduction.m`, `relative61_ss20.m`, `relative61_o20.m`, (E) Mazur)
  `prop:61`: for `d ∈ {15, …, 19, 21, 22}` and a point of order `61` over a number field of
  degree `d`, `Z ∉ {SS₁₅, SS₂₀, O₂₀}`. -/
  prop_61 : ∀ {d : ℕ}, (15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) → ∀ w : PointOfOrder d 61,
    ¬ IsOne (M.SS 61 15) (M.Z w) ∧ ¬ IsOne (M.SS 61 20) (M.Z w) ∧ ¬ IsOne M.O20_61 (M.Z w)
  /-- (O; uses `lem:frob2`, `lem:stab`, `lem:orbits`, `lem:CM`, (E) `lem:finite`,
  `prop:gonality`) the first part of the proof of `prop:nonordinary`: for a pair `(d, p)` of
  Table 4 with `p ≥ 73`, `p ∉ {97, 101}`, if no ordinary point is in the support of `Z`, then
  `hD = D` for `h = ⟨2⟩`, `⟨h⟩` acts freely on the support of `D`, and so the order `k` of `⟨2⟩`
  in `Δ(p)` divides `d`. -/
  nonordinary_stab : ∀ {d p k : ℕ}, IsLocal d p → 73 ≤ p → p ≠ 97 → p ≠ 101 →
    IsDiamondOrder p 2 k → ∀ w : PointOfOrder d p, ¬ M.HasOrdinary (M.Z w) → k ∣ d
  /-- (O; `lem:Y73`, `lem:Y89`, with the first part of the proof of `prop:nonordinary`) the last
  step of the proof of `prop:nonordinary`: for `(d, p) ∈ {(9, 73), (18, 73), (22, 89)}`, the
  support of `Z` contains an ordinary point (otherwise `D` is the pullback of an effective
  divisor of degree `≤ 2` without cusps on `X₁(p)/⟨2⟩`, contradicting `lem:Y73`, `lem:Y89`). -/
  nonordinary_Y : ∀ {d p : ℕ}, (d = 9 ∧ p = 73 ∨ d = 18 ∧ p = 73 ∨ d = 22 ∧ p = 89) →
    ∀ w : PointOfOrder d p, M.HasOrdinary (M.Z w)
  /-- (O; uses `lem:stabgen`, `lem:CM`, (E) `lem:finite`, `prop:gonality`) `prop:97`: for
  `16 ≤ d ≤ 22` and a point of order `97` over a number field of degree `d`, `Z ≠ SS₁₆`. -/
  prop_97 : ∀ {d : ℕ}, 16 ≤ d → d ≤ 22 → ∀ w : PointOfOrder d 97, ¬ IsOne (M.SS 97 16) (M.Z w)
  /-- (O; uses `lem:stabgen`, `lem:orbits`, `lem:frob2`, (F) `stabilizers.m`, (E) `lem:finite`,
  `prop:gonality`) `prop:113`: for a point of order `113` over a number field of degree `22`,
  `Z ∉ {O₈, 2O₈, O₈ + SS₇, O₈ + NC₁₄}`. -/
  prop_113 : ∀ w : PointOfOrder 22 113, ¬ M.entries113 (M.Z w)

/-- The intended meaning of the model objects (Sections 2.2, 5 and 6): degrees, kinds and numbers of
the named exceptional points, and the census of Table 5. These are **not** assumptions of
`local_exclusion` or of `Paper57.main`, which do not use them. They record what an intended model
(the actual closed points of `X₁(p)_{𝔽₂}` and the actual reduction map) satisfies, and they do not
constrain a model formally: a model with `Z = 0` and suitable finite types satisfies them (see
`review/2026-12-23-adversarial-local-lower.md`). They are kept as a separate target for Stage 2,
where the census (computed in `audit11/census_sources.m` and `audit11/stabilizers.m`) can be
checked. Categories as in `LocalInputs`. -/
structure LocalCensus (M : LocalModel) : Prop where
  /-- (M) `sec:trace`: `D̄ = Z + C'` has degree `d`, so `deg Z ≤ d`. -/
  deg_le : ∀ {d p : ℕ}, IsLocal d p → ∀ w : PointOfOrder d p, ((M.Z w).map M.deg).sum ≤ d
  /-- (M/F) `O₆` at `37` consists of ordinary closed points of degree `6` (`prop:37`). -/
  O6_37_spec : ∀ x ∈ M.O6_37, M.kind x = .ordinary ∧ M.deg x = 6
  /-- (M/F) `O₉` at `37`: ordinary, degree `9`. -/
  O9_37_spec : ∀ x ∈ M.O9_37, M.kind x = .ordinary ∧ M.deg x = 9
  /-- (M/F) first orbit `O₁₀` at `37`: ordinary, degree `10`. -/
  O10a_37_spec : ∀ x ∈ M.O10a_37, M.kind x = .ordinary ∧ M.deg x = 10
  /-- (M/F) second orbit `O₁₀` at `37`: ordinary, degree `10`. -/
  O10b_37_spec : ∀ x ∈ M.O10b_37, M.kind x = .ordinary ∧ M.deg x = 10
  /-- (M/F) `O₁₄` at `41`: ordinary, degree `14`. -/
  O14_41_spec : ∀ x ∈ M.O14_41, M.kind x = .ordinary ∧ M.deg x = 14
  /-- (M/F) `O₁₂` at `43`: ordinary, degree `12`. -/
  O12_43_spec : ∀ x ∈ M.O12_43, M.kind x = .ordinary ∧ M.deg x = 12
  /-- (M/F) `O₁₄` at `43`: ordinary, degree `14`. -/
  O14_43_spec : ∀ x ∈ M.O14_43, M.kind x = .ordinary ∧ M.deg x = 14
  /-- (M/F) `O₁₅` at `43`: ordinary, degree `15`. -/
  O15_43_spec : ∀ x ∈ M.O15_43, M.kind x = .ordinary ∧ M.deg x = 15
  /-- (M/F) `O₂₀` at `61`: ordinary, degree `20`. -/
  O20_61_spec : ∀ x ∈ M.O20_61, M.kind x = .ordinary ∧ M.deg x = 20
  /-- (M/F) `O₈` at `113`: ordinary, degree `8`. -/
  O8_113_spec : ∀ x ∈ M.O8_113, M.kind x = .ordinary ∧ M.deg x = 8
  /-- (F) `prop:37`: there are `3` closed points `O₆` (fixed by `⟨8⟩`). -/
  O6_37_card : M.O6_37.ncard = 3
  /-- (F) `prop:37`: there are `2` closed points `O₉` (the ordinary closed points of degree `9` fixed
  by `⟨4⟩`, among the `38` ordinary closed points of degree `9`). -/
  O9_37_card : M.O9_37.ncard = 2
  /-- (F) `prop:41`: there are `10` closed points `O₁₄` at `41`. -/
  O14_41_card : M.O14_41.ncard = 10
  /-- (F) `prop:43`: there are `21` closed points `O₁₄` at `43`. -/
  O14_43_card : M.O14_43.ncard = 21
  /-- (F) `prop:61`: there are `6` closed points `O₂₀` at `61`. -/
  O20_61_card : M.O20_61.ncard = 6
  /-- (F) `prop:113`: there are `7` closed points `O₈` at `113` (fixed by `⟨40⟩`). -/
  O8_113_card : M.O8_113.ncard = 7
  /-- (F) Table 5, the numbers in brackets: the number of closed points of the given kind and
  degree. -/
  census_card : ∀ (p : ℕ) (k : Kind) (n c : ℕ), (k, n, some c) ∈ table5 p →
    (M.pts p k n).ncard = c
  /-- (F) Table 5 is complete in the relevant range: for a pair `(d, p)` of Table 4, every
  supersingular point or non-rational cusp of degree at most `d` has a `(kind, degree)` listed in
  Table 5 at `p`. -/
  census_complete : ∀ {d p : ℕ}, IsLocal d p → ∀ x : M.Pt p, M.kind x ≠ .ordinary →
    M.deg x ≤ d → (M.kind x, M.deg x) ∈ table5Types p

/-! ## 3. Finite facts about Table 4 -/

/-- The degrees `d` in which `p` occurs in Table 4. -/
def degs (p : ℕ) : List ℕ := (List.range 23).filter fun d => decide (IsLocal d p)

/-- All the primes of Table 4. -/
def allLocalPrimes : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

lemma localPrimes_eq_nil {d : ℕ} (h : ¬ (9 ≤ d ∧ d ≤ 22)) : localPrimes d = [] := by
  unfold localPrimes
  split <;> first | rfl | omega

lemma isLocal_bounds {d p : ℕ} (h : IsLocal d p) : 9 ≤ d ∧ d ≤ 22 := by
  by_contra h'
  unfold IsLocal at h
  rw [localPrimes_eq_nil h'] at h
  simp at h

lemma mem_degs {d p : ℕ} (h : IsLocal d p) : d ∈ degs p := by
  have := isLocal_bounds h
  simp only [degs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, h⟩

lemma mem_allLocalPrimes_aux : ∀ d < 23, ∀ p ∈ localPrimes d, p ∈ allLocalPrimes := by
  decide

lemma mem_allLocalPrimes {d p : ℕ} (h : IsLocal d p) : p ∈ allLocalPrimes :=
  mem_allLocalPrimes_aux d (by have := isLocal_bounds h; omega) p h

/-! The Table 4 columns (each is also a consistency check of the transcription). -/

lemma degs_37 : degs 37 = [9, 11] := by decide
lemma degs_41 : degs 41 = [9, 10, 11, 12, 13, 15, 16] := by decide
lemma degs_43 : degs 43 = [9, 10, 11, 13, 16] := by decide
lemma degs_47 : degs 47 = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
lemma degs_53 : degs 53 = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := by decide
lemma degs_59 : degs 59 = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_61 : degs 61 = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22] := by decide
lemma degs_67 : degs 67 = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := by decide
lemma degs_71 : degs 71 = [14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_73 : degs 73 = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_79 : degs 79 = [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_83 : degs 83 = [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_89 : degs 89 = [14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_97 : degs 97 = [14, 15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_101 : degs 101 = [15, 16, 17, 18, 19, 20, 21, 22] := by decide
lemma degs_103 : degs 103 = [18, 19, 20, 21, 22] := by decide
lemma degs_107 : degs 107 = [20, 21, 22] := by decide
lemma degs_109 : degs 109 = [20, 21, 22] := by decide
lemma degs_113 : degs 113 = [22] := by decide

/-- Table 4 has `160` pairs. -/
lemma card_pairs : ((List.range 23).map fun d => (localPrimes d).length).sum = 160 := by decide

/-- The 19 primes of Table 4 are exactly `allLocalPrimes`, with the 160 pairs distributed as
above. -/
lemma card_pairs' : (allLocalPrimes.map fun p => (degs p).length).sum = 160 := by decide

/-! ## 4. `prop:sieve`, derived from `prop:cusps` and the Hecke-sieve computations -/

section
variable (M : LocalModel)

/-- For the pairs of Table 4 outside the range of `prop:cusps`, `Z = 0` is listed in Table 7.
(This is the case analysis behind "by `prop:cusps`, `Z ≠ 0`, apart from the cases listed in the
table".) -/
lemma table7_zero {d p : ℕ} (h : IsLocal d p)
    (hc : ¬ ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101)) : M.table7 d p 0 := by
  have hd := mem_degs h
  have hp := mem_allLocalPrimes h
  simp only [allLocalPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; omega)
  · -- 53
    rw [degs_53] at hd; simp at hd
    exact ⟨by omega, Or.inl rfl⟩
  · -- 73
    rw [degs_73] at hd; simp at hd
    exact ⟨by omega, fun x hx => by simp at hx⟩
  · -- 79
    rw [degs_79] at hd; simp at hd
    exact ⟨by omega, rfl⟩
  · -- 83
    rw [degs_83] at hd; simp at hd
    exact ⟨by omega, rfl⟩
  · -- 89
    rw [degs_89] at hd; simp at hd
    exact ⟨by omega, fun x hx => by simp at hx⟩
  · -- 103
    rw [degs_103] at hd; simp at hd
    exact ⟨by omega, rfl⟩
  · -- 107
    rw [degs_107] at hd; simp at hd
    exact ⟨by omega, rfl⟩
  · -- 109
    rw [degs_109] at hd; simp at hd
    exact ⟨by omega, fun x hx => by simp at hx⟩
  · -- 113
    rw [degs_113] at hd; simp at hd
    exact Or.inl ⟨hd, fun x hx => by simp at hx⟩

end

/-- `prop:sieve`: for a pair `(d, p)` of Table 4 and a point of order `p` over a number field of
degree `d`, the reduction `Z` of its trace divisor is one of the divisors listed for `p` in
Table 7 (in a row whose degree range contains `d`). Derived from `prop_cusps` and
`hecke_sieve`. -/
theorem prop_sieve (I : LocalInputs) {d p : ℕ} (h : IsLocal d p) (w : PointOfOrder d p) :
    I.M.table7 d p (I.M.Z w) := by
  rcases I.hecke_sieve h w with h0 | h7
  · by_cases hc : (p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101
    · exact absurd h0 (I.prop_cusps h hc w)
    · rw [h0]; exact table7_zero I.M h hc
  · exact h7

/-! ## 5. `prop:nonordinary`, derived from its two steps -/

/-- The orders of `⟨2⟩` in `Δ(p)` for the primes of `prop:nonordinary` (as in its proof:
`9, 39, 41, 11, 51, 53, 18, 14`). -/
lemma ord2_73 : IsDiamondOrder 73 2 9 := by decide
lemma ord2_79 : IsDiamondOrder 79 2 39 := by decide
lemma ord2_83 : IsDiamondOrder 83 2 41 := by decide
lemma ord2_89 : IsDiamondOrder 89 2 11 := by decide
lemma ord2_103 : IsDiamondOrder 103 2 51 := by decide
lemma ord2_107 : IsDiamondOrder 107 2 53 := by decide
lemma ord2_109 : IsDiamondOrder 109 2 18 := by decide
lemma ord2_113 : IsDiamondOrder 113 2 14 := by decide

/-- `prop:nonordinary`: for a pair `(d, p)` of Table 4 with `p ≥ 73` and `p ∉ {97, 101}`, the
support of `Z` contains an ordinary point. Derived from `nonordinary_stab`, `nonordinary_Y` and
the check that the order of `⟨2⟩` divides `d` only for `(9,73)`, `(18,73)`, `(22,89)`. -/
theorem prop_nonordinary (I : LocalInputs) {d p : ℕ} (h : IsLocal d p) (h73 : 73 ≤ p)
    (h97 : p ≠ 97) (h101 : p ≠ 101) (w : PointOfOrder d p) : I.M.HasOrdinary (I.M.Z w) := by
  by_contra hno
  have hd := mem_degs h
  have hp := mem_allLocalPrimes h
  simp only [allLocalPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; omega)
  · -- 73: ord 9
    have := I.nonordinary_stab h h73 h97 h101 ord2_73 w hno
    rw [degs_73] at hd; simp at hd
    have : d = 9 ∨ d = 18 := by omega
    exact hno (I.nonordinary_Y (by omega) w)
  · have := I.nonordinary_stab h h73 h97 h101 ord2_79 w hno
    rw [degs_79] at hd; simp at hd; omega
  · have := I.nonordinary_stab h h73 h97 h101 ord2_83 w hno
    rw [degs_83] at hd; simp at hd; omega
  · -- 89: ord 11
    have := I.nonordinary_stab h h73 h97 h101 ord2_89 w hno
    rw [degs_89] at hd; simp at hd
    have : d = 22 := by omega
    exact hno (I.nonordinary_Y (by omega) w)
  · have := I.nonordinary_stab h h73 h97 h101 ord2_103 w hno
    rw [degs_103] at hd; simp at hd; omega
  · have := I.nonordinary_stab h h73 h97 h101 ord2_107 w hno
    rw [degs_107] at hd; simp at hd; omega
  · have := I.nonordinary_stab h h73 h97 h101 ord2_109 w hno
    rw [degs_109] at hd; simp at hd; omega
  · have := I.nonordinary_stab h h73 h97 h101 ord2_113 w hno
    rw [degs_113] at hd; simp at hd; omega

/-! ## 6. The local exclusion -/

lemma not_hasOrdinary_of_isSumOf (M : LocalModel) {p : ℕ} {Z : Multiset (M.Pt p)}
    (hnord : ∀ t ∈ table5Types p, t.1 ≠ .ordinary) (hZ : M.IsSumOf (table5Types p) Z) :
    ¬ M.HasOrdinary Z := by
  rintro ⟨x, hx, hk⟩
  exact hnord _ (hZ x hx) hk

lemma not_hasOrdinary_zero (M : LocalModel) {p : ℕ} :
    ¬ M.HasOrdinary (0 : Multiset (M.Pt p)) := by
  rintro ⟨x, hx, -⟩; simp at hx

/-- **Local exclusion** (Sections 5 and 6, the last paragraph of the proof of `thm:main`): no
pair `(d, p)` of Table 4 occurs. For the 69 pairs at which Table 7 lists nothing for `d` (all `d`
at 47, 59, 67, 71, 101, and the small `d` at 41, 43, 61, 97), `hecke_sieve` and `prop_cusps` are the
whole argument; `37` is excluded directly by `prop_37`. -/
theorem local_exclusion (I : LocalInputs) {d p : ℕ} (h : IsLocal d p) : p ∉ S d := by
  rintro ⟨-, ⟨w⟩⟩
  have hd := mem_degs h
  have hs := prop_sieve I h w
  have hp := mem_allLocalPrimes h
  simp only [allLocalPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · -- 37: `prop:37`
    rw [degs_37] at hd; simp at hd
    rcases hd with rfl | rfl
    · exact I.prop_37.1 ⟨by decide, ⟨w⟩⟩
    · exact I.prop_37.2 ⟨by decide, ⟨w⟩⟩
  · -- 41: `prop:41`
    exact I.prop_41 hs.1 w hs.2
  · -- 43: `prop:43`
    rcases hs with ⟨hd', hZ⟩ | ⟨hd', hZ⟩
    · exact I.prop_43 hd' w (Or.inl hZ)
    · exact I.prop_43 (Or.inr hd') w (Or.inr hZ)
  · -- 47: no row in Table 7
    exact hs
  · -- 53: `prop:53`
    obtain ⟨⟨h9, h21⟩, hZ⟩ := hs
    rcases hZ with hZ | hZ
    · exact (I.prop_53 h9 h21 w).1 hZ
    · exact (I.prop_53 h9 h21 w).2 hZ
  · -- 59: no row in Table 7
    exact hs
  · -- 61: `prop:61`
    rcases hs with ⟨hd', hZ⟩ | ⟨hd', hZ | hZ⟩
    · exact (I.prop_61 hd' w).1 hZ
    · exact (I.prop_61 (by omega) w).2.1 hZ
    · exact (I.prop_61 (by omega) w).2.2 hZ
  · -- 67: no row in Table 7
    exact hs
  · -- 71: no row in Table 7
    exact hs
  · -- 73: `prop:nonordinary`
    exact not_hasOrdinary_of_isSumOf I.M (by decide) hs.2
      (prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w)
  · -- 79
    exact not_hasOrdinary_zero I.M (by
      have := prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w
      rwa [hs.2] at this)
  · -- 83
    exact not_hasOrdinary_zero I.M (by
      have := prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w
      rwa [hs.2] at this)
  · -- 89
    exact not_hasOrdinary_of_isSumOf I.M (by decide) hs.2
      (prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w)
  · -- 97: `prop:97`
    exact I.prop_97 hs.1.1 hs.1.2 w hs.2
  · -- 101: no row in Table 7
    exact hs
  · -- 103
    exact not_hasOrdinary_zero I.M (by
      have := prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w
      rwa [hs.2] at this)
  · -- 107
    exact not_hasOrdinary_zero I.M (by
      have := prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w
      rwa [hs.2] at this)
  · -- 109
    exact not_hasOrdinary_of_isSumOf I.M (by decide) hs.2
      (prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w)
  · -- 113: both routes
    rcases hs with ⟨-, hZ⟩ | ⟨rfl, hZ⟩
    · exact not_hasOrdinary_of_isSumOf I.M (by decide) hZ
        (prop_nonordinary I h (by norm_num) (by norm_num) (by norm_num) w)
    · exact I.prop_113 w hZ

/-! ## 7. Consistency checks

None of these is used above; they check the transcription of the tables and of the degree ranges
against Table 4 and against facts stated in the paper. -/

section Checks

/-- The primes of Table 4 outside the range of `prop:cusps` are exactly those at which Table 7
lists `0` (`53, 73, 79, 83, 89, 103, 107, 109, 113`); the primes with no row in Table 7
(`47, 59, 67, 71, 101`) are in the range of `prop:cusps`. -/
lemma check_zero_rows :
    allLocalPrimes.filter (fun p => !decide ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101)) =
      [53, 73, 79, 83, 89, 103, 107, 109, 113] := by decide

lemma isLocal_iff_mem_degs {d p : ℕ} : IsLocal d p ↔ d ∈ degs p :=
  ⟨mem_degs, fun h => by simp only [degs, List.mem_filter, decide_eq_true_eq] at h; exact h.2⟩

/-! The degree ranges of the Table 7 rows and of the Section 6 propositions, as written in
`LocalModel.table7` and in `LocalInputs`, are exactly the degrees `d` of Table 4 for `p` with
`d ≥ m`, where `m` is the smallest degree of an entry of the row: i.e. exactly the pairs of Table 4
that need the row. -/

/-- 37: the first row (entries of degree `6, 9`) and `prop:37`:
`{d | (d, 37) ∈ Table 4, d ≥ 0}` is `d = 9 ∨ d = 11`. -/
lemma range_37_0 (d : ℕ) : (IsLocal d 37 ∧ 0 ≤ d) ↔ (d = 9 ∨ d = 11) := by
  rw [isLocal_iff_mem_degs, degs_37]; simp

/-- 37: the second row (`O₁₀`):
`{d | (d, 37) ∈ Table 4, d ≥ 10}` is `d = 11`. -/
lemma range_37_10 (d : ℕ) : (IsLocal d 37 ∧ 10 ≤ d) ↔ (d = 11) := by
  rw [isLocal_iff_mem_degs, degs_37]; simp; omega

/-- 41: the row (`O₁₄`) and `prop:41`:
`{d | (d, 41) ∈ Table 4, d ≥ 14}` is `d = 15 ∨ d = 16`. -/
lemma range_41_14 (d : ℕ) : (IsLocal d 41 ∧ 14 ≤ d) ↔ (d = 15 ∨ d = 16) := by
  rw [isLocal_iff_mem_degs, degs_41]; simp; omega

/-- 43: the `O₁₂` row and `prop:43`:
`{d | (d, 43) ∈ Table 4, d ≥ 12}` is `d = 13 ∨ d = 16`. -/
lemma range_43_12 (d : ℕ) : (IsLocal d 43 ∧ 12 ≤ d) ↔ (d = 13 ∨ d = 16) := by
  rw [isLocal_iff_mem_degs, degs_43]; simp; omega

/-- 43: the second row (entries of degree `≥ 14`):
`{d | (d, 43) ∈ Table 4, d ≥ 14}` is `d = 16`. -/
lemma range_43_14 (d : ℕ) : (IsLocal d 43 ∧ 14 ≤ d) ↔ (d = 16) := by
  rw [isLocal_iff_mem_degs, degs_43]; simp; omega

/-- 53: the row (it contains `0`) and `prop:53`:
`{d | (d, 53) ∈ Table 4, d ≥ 0}` is `9 ≤ d ∧ d ≤ 21`. -/
lemma range_53_0 (d : ℕ) : (IsLocal d 53 ∧ 0 ≤ d) ↔ (9 ≤ d ∧ d ≤ 21) := by
  rw [isLocal_iff_mem_degs, degs_53]; simp; omega

/-- 61: the `SS₁₅` row and `prop:61`:
`{d | (d, 61) ∈ Table 4, d ≥ 15}` is `15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22`. -/
lemma range_61_15 (d : ℕ) :
    (IsLocal d 61 ∧ 15 ≤ d) ↔ (15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) := by
  rw [isLocal_iff_mem_degs, degs_61]; simp; omega

/-- 61: the `SS₂₀, O₂₀` row:
`{d | (d, 61) ∈ Table 4, d ≥ 20}` is `d = 21 ∨ d = 22`. -/
lemma range_61_20 (d : ℕ) : (IsLocal d 61 ∧ 20 ≤ d) ↔ (d = 21 ∨ d = 22) := by
  rw [isLocal_iff_mem_degs, degs_61]; simp; omega

/-- 73: the row (contains `0`):
`{d | (d, 73) ∈ Table 4, d ≥ 0}` is `9 ≤ d ∧ d ≤ 22`. -/
lemma range_73_0 (d : ℕ) : (IsLocal d 73 ∧ 0 ≤ d) ↔ (9 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_73]; simp; omega

/-- 79: the row `0`:
`{d | (d, 79) ∈ Table 4, d ≥ 0}` is `11 ≤ d ∧ d ≤ 22`. -/
lemma range_79_0 (d : ℕ) : (IsLocal d 79 ∧ 0 ≤ d) ↔ (11 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_79]; simp; omega

/-- 83: the row `0`:
`{d | (d, 83) ∈ Table 4, d ≥ 0}` is `12 ≤ d ∧ d ≤ 22`. -/
lemma range_83_0 (d : ℕ) : (IsLocal d 83 ∧ 0 ≤ d) ↔ (12 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_83]; simp; omega

/-- 89: the row (contains `0`):
`{d | (d, 89) ∈ Table 4, d ≥ 0}` is `14 ≤ d ∧ d ≤ 22`. -/
lemma range_89_0 (d : ℕ) : (IsLocal d 89 ∧ 0 ≤ d) ↔ (14 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_89]; simp; omega

/-- 97: the row (`SS₁₆`) and `prop:97`:
`{d | (d, 97) ∈ Table 4, d ≥ 16}` is `16 ≤ d ∧ d ≤ 22`. -/
lemma range_97_16 (d : ℕ) : (IsLocal d 97 ∧ 16 ≤ d) ↔ (16 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_97]; simp; omega

/-- 103: the row `0`:
`{d | (d, 103) ∈ Table 4, d ≥ 0}` is `18 ≤ d ∧ d ≤ 22`. -/
lemma range_103_0 (d : ℕ) : (IsLocal d 103 ∧ 0 ≤ d) ↔ (18 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_103]; simp; omega

/-- 107: the row `0`:
`{d | (d, 107) ∈ Table 4, d ≥ 0}` is `20 ≤ d ∧ d ≤ 22`. -/
lemma range_107_0 (d : ℕ) : (IsLocal d 107 ∧ 0 ≤ d) ↔ (20 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_107]; simp; omega

/-- 109: the row (contains `0`):
`{d | (d, 109) ∈ Table 4, d ≥ 0}` is `20 ≤ d ∧ d ≤ 22`. -/
lemma range_109_0 (d : ℕ) : (IsLocal d 109 ∧ 0 ≤ d) ↔ (20 ≤ d ∧ d ≤ 22) := by
  rw [isLocal_iff_mem_degs, degs_109]; simp; omega

/-- 113: both rows and `prop:113`:
`{d | (d, 113) ∈ Table 4, d ≥ 0}` is `d = 22`. -/
lemma range_113_0 (d : ℕ) : (IsLocal d 113 ∧ 0 ≤ d) ↔ (d = 22) := by
  rw [isLocal_iff_mem_degs, degs_113]; simp

/-- The order of `⟨2⟩` in `Δ(p)` for the 19 primes of Table 4 (checked in `check_ord2`). -/
def ord2Table : List (ℕ × ℕ) :=
  [(37, 18), (41, 10), (43, 7), (47, 23), (53, 26), (59, 29), (61, 30), (67, 33), (71, 35),
    (73, 9), (79, 39), (83, 41), (89, 11), (97, 24), (101, 50), (103, 51), (107, 53), (109, 18),
    (113, 14)]

lemma check_ord2 :
    ord2Table.map Prod.fst = allLocalPrimes ∧ ∀ t ∈ ord2Table, IsDiamondOrder t.1 2 t.2 := by
  decide

/-- The largest `d` with `(d, p)` in Table 4. -/
def maxDeg (p : ℕ) : ℕ := (degs p).foldr max 0

/-- Table 5 against the order `k` of `⟨2⟩` in `Δ(p)`:
* the non-rational cusps are permuted by Frobenius as `⟨2⟩^{±1}` (proof of `lem:frob2`), so they
  all have degree `k`: every `NC` entry of Table 5 has degree `k`, and Table 5 has an `NC` entry
  exactly when `k ≤` the largest `d` for `p` in Table 4;
* on the supersingular points `Φ² = ⟨2⟩` ([NajmanBounds, Lemma 3.2]), so the degree of every `SS`
  entry divides `2k`;
* no entry of Table 5 is ordinary. -/
lemma check_table5 : ∀ t ∈ ord2Table,
    (∀ e ∈ table5Types t.1, (e.1 = .nonRationalCusp → e.2 = t.2) ∧
      (e.1 = .supersingular → e.2 ∣ 2 * t.2) ∧ e.1 ≠ .ordinary) ∧
    ((Kind.nonRationalCusp, t.2) ∈ table5Types t.1 ↔ t.2 ≤ maxDeg t.1) := by
  decide

/-- The orders in `Δ(p)` of the diamond operators named in Section 6: `⟨8⟩, ⟨4⟩, ⟨6⟩` at `37`
(orders `6, 9, 2`), `⟨37⟩, ⟨2⟩` at `43` (`3, 7`), `⟨10⟩` at `53` (`13`), `⟨3⟩ = ⟨2⟩^6` at `61`
(`5`), `⟨40⟩` at `113` (`8`); `Δ(61)` and `Δ(97)` are cyclic of orders `30` and `48`
(generated by `⟨2⟩` and `⟨5⟩`). -/
lemma check_diamonds :
    IsDiamondOrder 37 8 6 ∧ IsDiamondOrder 37 4 9 ∧ IsDiamondOrder 37 6 2 ∧
    IsDiamondOrder 43 37 3 ∧ IsDiamondOrder 43 2 7 ∧ IsDiamondOrder 53 10 13 ∧
    IsDiamondOrder 61 3 5 ∧ 2 ^ 6 % 61 = 3 ∧ IsDiamondOrder 113 40 8 ∧
    IsDiamondOrder 61 2 30 ∧ IsDiamondOrder 97 5 48 := by decide

/-- The pairs `(d, p)` of `prop:nonordinary` for which the order of `⟨2⟩` divides `d` are
exactly `(9, 73)`, `(18, 73)` and `(22, 89)` ("we check this"). -/
lemma check_nonordinary_pairs :
    ((List.range 23).flatMap fun d => ((localPrimes d).filter fun p =>
        decide (73 ≤ p ∧ p ≠ 97 ∧ p ≠ 101) &&
        ((p == 73 && d % 9 == 0) || (p == 79 && d % 39 == 0) || (p == 83 && d % 41 == 0) ||
          (p == 89 && d % 11 == 0) || (p == 103 && d % 51 == 0) ||
          (p == 107 && d % 53 == 0) || (p == 109 && d % 18 == 0) ||
          (p == 113 && d % 14 == 0))).map fun p => (d, p)) =
      [(9, 73), (18, 73), (22, 89)] := by decide

/-- Every pair of Table 4 with `p ≥ 73`, `p ∉ {97, 101}` has `p` among the eight primes of the
proof of `prop:nonordinary`. -/
lemma check_nonordinary_primes :
    allLocalPrimes.filter (fun p => decide (73 ≤ p ∧ p ≠ 97 ∧ p ≠ 101)) =
      [73, 79, 83, 89, 103, 107, 109, 113] := by decide

/-- The Table 5 data at the primes of the "sums of …" rows of Table 7. -/
lemma check_table5_sums :
    table5Types 73 = [(.supersingular, 6), (.supersingular, 18), (.nonRationalCusp, 9)] ∧
    table5Types 89 = [(.supersingular, 22), (.nonRationalCusp, 11)] ∧
    table5Types 109 = [(.supersingular, 9), (.supersingular, 12), (.nonRationalCusp, 18)] ∧
    table5Types 113 = [(.supersingular, 7), (.nonRationalCusp, 14)] := by decide

end Checks

end Paper57

