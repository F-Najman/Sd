import Paper57.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-!
# Paper 57, Stage 1: a sanity check of the definition of `S`

An explicit witness shows that the definition is not vacuous: `2 ∈ S 1`, from the curve
`y² = x³ − x` over `ℚ` and its point `(0, 0)`, which has order exactly `2` in mathlib's group law.
-/

namespace Paper57

/-- The curve `y² = x³ − x` over `ℚ`. -/
def sanityCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

instance : sanityCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  simp [sanityCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma sanity_nonsingular : sanityCurve.toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, ?_⟩
  · simp [sanityCurve, WeierstrassCurve.Affine.equation_iff]
  · left; simp [sanityCurve]

/-- The point `(0, 0)`. -/
def sanityPoint : sanityCurve.toAffine.Point := .some 0 0 sanity_nonsingular

lemma sanityPoint_ne_zero : sanityPoint ≠ 0 := by
  simp [sanityPoint]

lemma two_smul_sanityPoint : (2 : ℕ) • sanityPoint = 0 := by
  rw [two_nsmul]
  unfold sanityPoint
  rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
  simp [sanityCurve, WeierstrassCurve.Affine.negY]

lemma addOrderOf_sanityPoint : addOrderOf sanityPoint = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime two_smul_sanityPoint sanityPoint_ne_zero

/-- The witness: the point `(0, 0)` of order `2` on `y² = x³ − x` over `ℚ`. -/
def sanityWitness : PointOfOrder 1 2 where
  K := ℚ
  finrank_eq := Module.finrank_self ℚ
  E := sanityCurve
  P := sanityPoint
  addOrderOf_eq := addOrderOf_sanityPoint

/-- `2 ∈ S 1`: the definition of `S` admits genuine witnesses. -/
theorem two_mem_S_one : 2 ∈ S 1 := ⟨Nat.prime_two, ⟨sanityWitness⟩⟩

end Paper57
