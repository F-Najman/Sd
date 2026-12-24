import Paper57.Stage2.Sieve.Reduction

/-!
# Paper 57, Stage 2, track A: `lem:hecke` for the real reduction

Paper: `sections/05_local.tex`, `\label{lem:hecke}`, with `lem:finite` and `lem:torsion` of
`sections/02_notation.tex`, and Table `alpha` (`\label{table:alpha}`).

`lem:hecke`: let `D` be the trace divisor of a point of order `p` over a number field of degree
`d`, `α ∈ ℤ[Δ(p)]` with `α J₁(p)(ℚ)` finite, and `q ≠ p` an odd prime. Then `α A_q Z` is
principal on `X₁(p)_{𝔽₂}`.

`HeckeLemma R H` states it for the `α` used at the primes of Table 4:
* `hecke_aug0`: any `α ∈ ℤ[Δ(p)]` of augmentation `0` (it kills the trivial character) at a
  non-strange prime (by `lem:finite`, `α J₁(p)(ℚ)` is finite; the strange primes below `200` are
  `61, 97, 101, 181, 193`, `sections/02_notation.tex`, after `lem:orbits`); `hecke_dia`
  (`α = ⟨a⟩ - 1`, Table `alpha`, "other `p`") is derived from it;
* `hecke_finite`: any `α` at `p ∈ {41, 47, 59, 71}`, where `J₁(p)(ℚ)` is finite (`lem:finite`);
  `hecke_one` (`α = 1`) is derived from it;
* `α = (σ - 1)(σ⁵ + 1)` at `p = 101`, `α = σ⁶ - 1` at `p = 61`, and the three `α` at `p = 97`
  (Table `alpha`).

Here `Z` is `R.Zfull w`, the part off the `𝔽₂`-rational cusps of the reduction of the trace
divisor *as defined* in `Reduction.lean`; the hypothesis is the paper's lemma for these objects.
-/

namespace Paper57.Stage2.Sieve

open Paper57

/-- The three `α` of Table `alpha` at `97` (as lists `(c, e)` for `∑ c σ^e`): `σ¹² - 1`,
`(σ - 1) Φ₁₂(σ) = σ⁵ - σ⁴ - σ³ + σ² + σ - 1`, `(σ - 1)(σ⁶ + 1) = σ⁷ - σ⁶ + σ - 1`. -/
def alphas97 : List (List (ℤ × ℕ)) :=
  [[(1, 12), (-1, 0)], [(1, 5), (-1, 4), (-1, 3), (1, 2), (1, 1), (-1, 0)],
    [(1, 7), (-1, 6), (1, 1), (-1, 0)]]

/-- (O; uses (E) `lem:finite` (Kato's theorem and the list of strange characters of [DSt]) and
`lem:torsion` b), c) (Eichler–Shimura, Katz, the cuspidal formulas of [DKSS], [Parent])) `lem:hecke`
for the real reduction `Z = R.Zfull w`, for the `α` of Table `alpha` at the non-strange primes. -/
structure HeckeLemma {X : X1Model} {F : F2Model} (R : RedModel X F) (H : HeckeF2 F) : Prop where
  /-- any `α ∈ ℤ[Δ(p)]` at `p ∈ {41, 47, 59, 71}` (`J₁(p)(ℚ)` finite, so `α J₁(p)(ℚ)` is finite):
  `α A_q Z` is principal. -/
  hecke_finite : ∀ {d p : ℕ} (w : PointOfOrder d p) (a : ℕ) (α : List (ℤ × ℕ)) (q : ℕ),
    (p = 41 ∨ p = 47 ∨ p = 59 ∨ p = 71) → Nat.Coprime a p → q.Prime → q ≠ 2 → q ≠ p →
    H.Principal (H.alphaDiv a α q (R.Zfull w))
  /-- `α ∈ ℤ[Δ(p)]` with augmentation `0` (it kills the trivial character), at a prime of Table 4
  which is not strange (`lem:finite`: then `α J₁(p)(ℚ)` is finite), for `σ = ⟨a⟩`, `a` prime to
  `p`: `α A_q Z` is principal. -/
  hecke_aug0 : ∀ {d p : ℕ} (w : PointOfOrder d p) (a : ℕ) (α : List (ℤ × ℕ)) (q : ℕ),
    p ∈ allLocalPrimes → p ≠ 61 → p ≠ 97 → p ≠ 101 → Nat.Coprime a p →
    (α.map (·.1)).sum = 0 → q.Prime → q ≠ 2 → q ≠ p →
    H.Principal (H.alphaDiv a α q (R.Zfull w))
  /-- `α = (σ - 1)(σ⁵ + 1) = σ⁶ - σ⁵ + σ - 1` at `p = 101`, for a generator `σ = ⟨a⟩` of
  `Δ(101)` (it kills the trivial character and the characters of order `10`, which include the
  strange characters modulo `101`): `α A_q Z` is principal. -/
  hecke_101 : ∀ {d : ℕ} (w : PointOfOrder d 101) (a q : ℕ), IsDiamondOrder 101 a 50 →
    q.Prime → q ≠ 2 → q ≠ 101 →
    H.Principal (H.alphaDiv a [(1, 6), (-1, 5), (1, 1), (-1, 0)] q (R.Zfull w))
  /-- `α = σ⁶ - 1` at `p = 61`, for a generator `σ = ⟨a⟩` of `Δ(61)` (it kills the characters of
  order dividing `6`: the trivial character and the strange characters modulo `61`, of order `6`):
  `α A_q Z` is principal. -/
  hecke_61 : ∀ {d : ℕ} (w : PointOfOrder d 61) (a q : ℕ), IsDiamondOrder 61 a 30 →
    q.Prime → q ≠ 2 → q ≠ 61 → H.Principal (H.alphaDiv a [(1, 6), (-1, 0)] q (R.Zfull w))
  /-- the three `α` of Table `alpha` at `p = 97`, for a generator `σ = ⟨a⟩` of `Δ(97)` (they kill
  the trivial character and the characters of order `12`, which include the strange characters
  modulo `97`): `α A_q Z` is principal. -/
  hecke_97 : ∀ {d : ℕ} (w : PointOfOrder d 97) (α : List (ℤ × ℕ)) (a q : ℕ), α ∈ alphas97 →
    IsDiamondOrder 97 a 48 → q.Prime → q ≠ 2 → q ≠ 97 → H.Principal (H.alphaDiv a α q (R.Zfull w))

namespace HeckeLemma

variable {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F} (hH : HeckeLemma R H)
include hH

/-- `lem:hecke` for `α = ⟨a⟩ - 1` at a non-strange prime of Table 4 (from `hecke_aug0`). -/
theorem hecke_dia {d p : ℕ} (w : PointOfOrder d p) (a q : ℕ) (hp : p ∈ allLocalPrimes)
    (h61 : p ≠ 61) (h97 : p ≠ 97) (h101 : p ≠ 101) (ha : Nat.Coprime a p) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) : H.Principal (H.sieveDiv a q (R.Zfull w)) := by
  rw [HeckeF2.sieveDiv_eq_alphaDiv]
  exact hH.hecke_aug0 w a _ q hp h61 h97 h101 ha (by decide) hq hq2 hqp

/-- `lem:hecke` for `α = 1` at `p ∈ {41, 47, 59, 71}` (from `hecke_finite`). -/
theorem hecke_one {d p : ℕ} (w : PointOfOrder d p) (q : ℕ)
    (hp : p = 41 ∨ p = 47 ∨ p = 59 ∨ p = 71) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    H.Principal (H.aDiv q (R.Zfull w)) := by
  rw [HeckeF2.aDiv_eq_alphaDiv H 1]
  exact hH.hecke_finite w 1 _ q hp (Nat.coprime_one_left p) hq hq2 hqp

end HeckeLemma

end Paper57.Stage2.Sieve
