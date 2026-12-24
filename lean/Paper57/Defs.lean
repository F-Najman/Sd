import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-!
# Paper 57, Stage 1: the frozen definitions

Derickx, Najman and Stoll, *Points of prime order on elliptic curves over number fields of degree 9
to 22*. Manuscript: `Overleaf manuscript` at commit `c179ab2b5faa3f5c808d880fc890a4a306c93aa5`,
`sections/01_intro.tex`, `\label{thm:main}` (Theorem 1.1).

This file contains only definitions. It is the part of the project whose meaning must be compared
with the paper. These definitions are shared by all three stages.

* `PointOfOrder d p`: a number field `K` with `[K : ℚ] = d` (exactly), an elliptic curve `E/K`
  (a Weierstrass curve with unit discriminant, `WeierstrassCurve.IsElliptic`), and a `K`-rational
  point `P` of `E` (mathlib's nonsingular points with the chord-tangent group law) of order exactly
  `p`. The point need not generate `E(K)_tors`, and the field of moduli of `(E, P)` may have degree
  a proper divisor of `d`.
* `S d`: the primes `p` admitting such a point. Small primes (2, 3, ...) are included.
* `P b`: the primes `p ≤ b` (the paper's `Primes(b)`).
* `claimed d`: the right-hand side of Theorem 1.1 for `9 ≤ d ≤ 22`.
* `localPrimes d`: Table 4 (`\label{table:local}`), with the ellipses `a,…,b` expanded to all the
  primes from `a` to `b`, as stated in the caption of the table.

Universes: the number field `K` lives in `Type`. Every number field is isomorphic to one in `Type`
(for instance a subfield of `ℂ`), so this is no restriction.
-/

namespace Paper57

/-- A point of exact order `p` on an elliptic curve over a number field of degree exactly `d`. -/
structure PointOfOrder (d p : ℕ) : Type 1 where
  /-- the number field -/
  K : Type
  [instField : Field K]
  [instNumberField : NumberField K]
  /-- a decision procedure for equality in `K`, needed by mathlib's group law on points; any two
  are equal (`DecidableEq K` is a subsingleton), so this choice does not affect the meaning -/
  [instDecEq : DecidableEq K]
  /-- `[K : ℚ] = d` -/
  finrank_eq : Module.finrank ℚ K = d
  /-- the elliptic curve, as a Weierstrass curve over `K` -/
  E : WeierstrassCurve K
  [instElliptic : E.IsElliptic]
  /-- the point, a `K`-rational point of `E` (the identity or a nonsingular affine point) -/
  P : E.toAffine.Point
  /-- `P` has order exactly `p` in the group `E(K)` -/
  addOrderOf_eq : addOrderOf P = p

attribute [instance] PointOfOrder.instField PointOfOrder.instNumberField PointOfOrder.instDecEq
  PointOfOrder.instElliptic

/-- `S d` is the set of primes `p` for which there exists an elliptic curve over a number field of
degree `d` with a point of order `p` (the paper's `S(d)`, following [DKSS, Definition 1.1]). -/
def S (d : ℕ) : Set ℕ := {p | p.Prime ∧ Nonempty (PointOfOrder d p)}

/-- The primes `p ≤ b` (the paper's `Primes(b)`). -/
def P (b : ℕ) : Set ℕ := {p | p.Prime ∧ p ≤ b}

/-- The right-hand side of Theorem 1.1 (`thm:main`), for `9 ≤ d ≤ 22`. -/
def claimed : ℕ → Set ℕ
  | 9 => P 31
  | 11 => P 31
  | 10 => P 37
  | 13 => P 37
  | 16 => P 37
  | 12 => P 37 ∪ {43}
  | 15 => P 37 ∪ {43}
  | 14 => P 43
  | 17 => P 43
  | 18 => P 43
  | 19 => P 43
  | 20 => P 47 ∪ {61}
  | 21 => P 47
  | 22 => P 53 ∪ {67}
  | _ => ∅

/-- The primes `q` with `a ≤ q ≤ b`, in increasing order (the caption of Table 4 uses `a,…,b` for
these). -/
def primesFromTo (a b : ℕ) : List ℕ := (List.range' a (b + 1 - a)).filter Nat.Prime

/-- Table 4 (`\label{table:local}`): for `9 ≤ d ≤ 22`, the primes `p` treated in Sections 5 and 6
(the primes that remain after Propositions 4.11, 4.12, 4.13 and 4.15), with `a,…,b` read as
`primesFromTo a b`. Each row is the list of the paper; rows `21` and `22` are written differently
(the paper has `53,59,61,67,…,109` and `59,61,71,73,…,113`), with the same primes, as checked by
`scripts/compare_tables.py`. -/
def localPrimes : ℕ → List ℕ
  | 9 => [37, 41, 43, 53, 61, 67, 73]
  | 10 => [41, 43, 47, 53, 59, 61, 67, 73]
  | 11 => [37, 41, 43, 47, 53, 59, 61, 67, 73, 79]
  | 12 => [41, 47, 53, 59, 61, 67, 73, 79, 83]
  | 13 => [41, 43, 47, 53, 59, 61, 67, 73, 79, 83]
  | 14 => [47] ++ primesFromTo 53 97
  | 15 => [41, 47] ++ primesFromTo 53 101
  | 16 => [41, 43, 47] ++ primesFromTo 53 101
  | 17 => [47] ++ primesFromTo 53 101
  | 18 => [47] ++ primesFromTo 53 103
  | 19 => [47] ++ primesFromTo 53 103
  | 20 => [53, 59, 67] ++ primesFromTo 71 109
  | 21 => primesFromTo 53 109
  | 22 => [59, 61] ++ primesFromTo 71 113
  | _ => []

/-- `(d, p)` is one of the pairs of Table 4. -/
def IsLocal (d p : ℕ) : Prop := p ∈ localPrimes d

instance (d p : ℕ) : Decidable (IsLocal d p) := by unfold IsLocal; infer_instance

end Paper57
