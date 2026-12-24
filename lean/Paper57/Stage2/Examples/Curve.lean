import Paper57.Stage2.Examples.PolyList
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Paper 57, Stage 2 (track B): mathlib's group law checked on coefficient lists

`K` is a field, `α ∈ K` a root of a list `F` (via `φ : ℚ →+* K`), and `ev = evalL φ α`. A
Weierstrass curve `curveL A1 A2 A3 A4 A6` has coefficients `ev Aᵢ`. The lemmas below turn list
identities modulo `F` (checked by the kernel, `remL F (subL a b) = []`) into statements about
mathlib's points: `Point.some` and its addition `Point.add`, via `add_of_X_ne`, `add_self_of_Y_ne`,
`slope_of_X_ne`, `slope_of_Y_ne` and `neg_some`. No formula for the group law is assumed: the
coordinates of a sum are identified with mathlib's `addX`/`addY` of mathlib's `slope`.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage2.Examples

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## List versions of the formulas -/

/-- `-y - a₁x - a₃` (mathlib's `negY`), on lists modulo `F`. -/
def negYL (F A1 A3 X Y : List ℚ) : List ℚ := subL (subL (negL Y) (mulModL F A1 X)) A3

/-- `ℓ² + a₁ℓ - a₂ - x₁ - x₂` (mathlib's `addX`). -/
def addXL (F A1 A2 X1 X2 L : List ℚ) : List ℚ :=
  subL (subL (subL (addL (mulModL F L L) (mulModL F A1 L)) A2) X1) X2

/-- `ℓ(x₃ - x₁) + y₁` (mathlib's `negAddY`, with `x₃` for `addX`). -/
def negAddYL (F X1 Y1 X3 L : List ℚ) : List ℚ := addL (mulModL F L (subL X3 X1)) Y1

/-- `y² + a₁xy + a₃y - (x³ + a₂x² + a₄x + a₆)`. -/
def eqnL (F A1 A2 A3 A4 A6 X Y : List ℚ) : List ℚ :=
  subL (addL (addL (mulModL F Y Y) (mulModL F (mulModL F A1 X) Y)) (mulModL F A3 Y))
    (addL (addL (addL (mulModL F (mulModL F X X) X) (mulModL F A2 (mulModL F X X)))
      (mulModL F A4 X)) A6)

/-- The discriminant, by mathlib's formula in terms of `b₂, b₄, b₆, b₈`. -/
def deltaL (F A1 A2 A3 A4 A6 : List ℚ) : List ℚ :=
  let b2 := addL (mulModL F A1 A1) (smulL 4 A2)
  let b4 := addL (smulL 2 A4) (mulModL F A1 A3)
  let b6 := addL (mulModL F A3 A3) (smulL 4 A6)
  let b8 := subL (addL (subL (addL (mulModL F (mulModL F A1 A1) A6) (smulL 4 (mulModL F A2 A6)))
      (mulModL F (mulModL F A1 A3) A4)) (mulModL F A2 (mulModL F A3 A3))) (mulModL F A4 A4)
  addL (subL (subL (negL (mulModL F (mulModL F b2 b2) b8)) (smulL 8 (mulModL F (mulModL F b4 b4) b4)))
      (smulL 27 (mulModL F b6 b6))) (smulL 9 (mulModL F (mulModL F b2 b4) b6))

/-- `isZero (remL F (a - b))`: the identity `a = b` modulo `F`. -/
def eqModL (F a b : List ℚ) : Bool := remL F (subL a b) == []

/-- The checks of a chord step `(x₁, y₁) + (x₂, y₂) = (x₃, y₃)` with slope `ℓ` and
`u (x₁ - x₂) = 1`. -/
def chordOK (F A1 A2 A3 X1 Y1 X2 Y2 X3 Y3 L U : List ℚ) : Bool :=
  eqModL F (mulModL F U (subL X1 X2)) [1] &&
  eqModL F (mulModL F L (subL X1 X2)) (subL Y1 Y2) &&
  eqModL F X3 (addXL F A1 A2 X1 X2 L) &&
  eqModL F Y3 (negYL F A1 A3 X3 (negAddYL F X1 Y1 X3 L))

/-- The checks of a tangent step `2 (x₁, y₁) = (x₃, y₃)` with slope `ℓ` and
`u (y₁ - negY x₁ y₁) = 1`. -/
def tangentOK (F A1 A2 A3 A4 X1 Y1 X3 Y3 L U : List ℚ) : Bool :=
  eqModL F (mulModL F U (subL Y1 (negYL F A1 A3 X1 Y1))) [1] &&
  eqModL F (mulModL F L (subL Y1 (negYL F A1 A3 X1 Y1)))
    (subL (addL (addL (smulL 3 (mulModL F X1 X1)) (smulL 2 (mulModL F A2 X1))) A4)
      (mulModL F A1 Y1)) &&
  eqModL F X3 (addXL F A1 A2 X1 X1 L) &&
  eqModL F Y3 (negYL F A1 A3 X3 (negAddYL F X1 Y1 X3 L))

/-- The checks of `(x', y') = -(x, y)`. -/
def negOK (F A1 A3 X Y X' Y' : List ℚ) : Bool :=
  eqModL F X' X && eqModL F Y' (negYL F A1 A3 X Y)

section Field

variable {K : Type*} [Field K] (φ : ℚ →+* K) (α : K)

/-- The Weierstrass curve with coefficients `ev Aᵢ`. -/
def curveL (A1 A2 A3 A4 A6 : List ℚ) : WeierstrassCurve K :=
  ⟨evalL φ α A1, evalL φ α A2, evalL φ α A3, evalL φ α A4, evalL φ α A6⟩

lemma curveL_a (A1 A2 A3 A4 A6 : List ℚ) :
    (curveL φ α A1 A2 A3 A4 A6).toAffine.a₁ = evalL φ α A1 ∧
    (curveL φ α A1 A2 A3 A4 A6).toAffine.a₂ = evalL φ α A2 ∧
    (curveL φ α A1 A2 A3 A4 A6).toAffine.a₃ = evalL φ α A3 ∧
    (curveL φ α A1 A2 A3 A4 A6).toAffine.a₄ = evalL φ α A4 ∧
    (curveL φ α A1 A2 A3 A4 A6).toAffine.a₆ = evalL φ α A6 := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {φ α} {F : List ℚ} (hF : evalL φ α F = 0)
include hF

lemma ev_eq_of_eqModL {a b : List ℚ} (h : eqModL F a b = true) : evalL φ α a = evalL φ α b :=
  evalL_eq_of_remL hF (by simpa [eqModL] using h)

omit hF in
lemma ev_one : evalL φ α [1] = 1 := by simp

lemma ev_negYL (A1 A3 X Y : List ℚ) :
    evalL φ α (negYL F A1 A3 X Y) = -evalL φ α Y - evalL φ α A1 * evalL φ α X - evalL φ α A3 := by
  simp [negYL, evalL_subL, evalL_negL, evalL_mulModL hF]

lemma ev_addXL (A1 A2 X1 X2 L : List ℚ) :
    evalL φ α (addXL F A1 A2 X1 X2 L) = evalL φ α L ^ 2 + evalL φ α A1 * evalL φ α L -
      evalL φ α A2 - evalL φ α X1 - evalL φ α X2 := by
  simp [addXL, evalL_subL, evalL_addL, evalL_mulModL hF]; ring

lemma ev_negAddYL (X1 Y1 X3 L : List ℚ) :
    evalL φ α (negAddYL F X1 Y1 X3 L) =
      evalL φ α L * (evalL φ α X3 - evalL φ α X1) + evalL φ α Y1 := by
  simp [negAddYL, evalL_subL, evalL_addL, evalL_mulModL hF]

variable [DecidableEq K]

/-- The curve is elliptic if `u Δ = 1` modulo `F`. -/
lemma isElliptic_of_deltaL (A1 A2 A3 A4 A6 U : List ℚ)
    (h : eqModL F (mulModL F U (deltaL F A1 A2 A3 A4 A6)) [1] = true) :
    (curveL φ α A1 A2 A3 A4 A6).IsElliptic := by
  rw [isElliptic_iff]
  have h' := ev_eq_of_eqModL hF h
  rw [evalL_mulModL hF, ev_one] at h'
  have hΔ : evalL φ α (deltaL F A1 A2 A3 A4 A6) = (curveL φ α A1 A2 A3 A4 A6).Δ := by
    simp only [deltaL, evalL_addL, evalL_subL, evalL_negL, evalL_smulL, evalL_mulModL hF,
      WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, curveL, map_ofNat]
    ring
  rw [← hΔ]
  exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h'; exact zero_ne_one h')

/-- A point satisfying the equation (modulo `F`) on an elliptic curve is nonsingular. -/
lemma nonsingular_of_eqnL (A1 A2 A3 A4 A6 X Y : List ℚ)
    [(curveL φ α A1 A2 A3 A4 A6).IsElliptic]
    (h : eqModL F (eqnL F A1 A2 A3 A4 A6 X Y) [] = true) :
    (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X) (evalL φ α Y) := by
  rw [← equation_iff_nonsingular, equation_iff']
  have h' := ev_eq_of_eqModL hF h
  simp only [eqnL, evalL_addL, evalL_subL, evalL_mulModL hF, evalL_nil] at h'
  obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
  rw [e1, e2, e3, e4, e6, ← h']; ring

variable {A1 A2 A3 A4 A6 : List ℚ}

/-- A chord step. -/
lemma chord_step {X1 Y1 X2 Y2 X3 Y3 L U : List ℚ}
    (h1 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X1) (evalL φ α Y1))
    (h2 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X2) (evalL φ α Y2))
    (h : chordOK F A1 A2 A3 X1 Y1 X2 Y2 X3 Y3 L U = true) :
    ∃ h3 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X3) (evalL φ α Y3),
      Point.some _ _ h1 + Point.some _ _ h2 = Point.some _ _ h3 := by
  simp only [chordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hU, hL⟩, hX⟩, hY⟩ := h
  have hU' := ev_eq_of_eqModL hF hU
  rw [evalL_mulModL hF, evalL_subL, ev_one] at hU'
  have hx : evalL φ α X1 ≠ evalL φ α X2 := by
    intro e; rw [e, sub_self, mul_zero] at hU'; exact zero_ne_one hU'
  have hL' := ev_eq_of_eqModL hF hL
  rw [evalL_mulModL hF, evalL_subL, evalL_subL] at hL'
  have hsl : (curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X2) (evalL φ α Y1) (evalL φ α Y2) = evalL φ α L := by
    rw [slope_of_X_ne hx, ← hL', mul_div_assoc, div_self (sub_ne_zero.mpr hx), mul_one]
  have hX' := ev_eq_of_eqModL hF hX
  rw [ev_addXL hF] at hX'
  have hY' := ev_eq_of_eqModL hF hY
  rw [ev_negYL hF, ev_negAddYL hF] at hY'
  have hxe : evalL φ α X3 = (curveL φ α A1 A2 A3 A4 A6).toAffine.addX (evalL φ α X1) (evalL φ α X2)
      ((curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X2) (evalL φ α Y1) (evalL φ α Y2)) := by
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    rw [hsl, hX', addX, e1, e2]
  have hye : evalL φ α Y3 = (curveL φ α A1 A2 A3 A4 A6).toAffine.addY (evalL φ α X1) (evalL φ α X2) (evalL φ α Y1)
      ((curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X2) (evalL φ α Y1) (evalL φ α Y2)) := by
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    rw [hsl, hY', hX', addY, negAddY, negY, addX, e1, e2, e3]
  have h3 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X3) (evalL φ α Y3) := by
    rw [hxe, hye]; exact nonsingular_add h1 h2 (fun hxy => hx hxy.1)
  refine ⟨h3, ?_⟩
  rw [Point.add_of_X_ne hx]
  simp only [Point.some.injEq]
  exact ⟨hxe.symm, hye.symm⟩

/-- A tangent step. -/
lemma tangent_step {X1 Y1 X3 Y3 L U : List ℚ}
    (h1 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X1) (evalL φ α Y1))
    (h : tangentOK F A1 A2 A3 A4 X1 Y1 X3 Y3 L U = true) :
    ∃ h3 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X3) (evalL φ α Y3),
      Point.some _ _ h1 + Point.some _ _ h1 = Point.some _ _ h3 := by
  simp only [tangentOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hU, hL⟩, hX⟩, hY⟩ := h
  have hU' := ev_eq_of_eqModL hF hU
  rw [evalL_mulModL hF, evalL_subL, ev_negYL hF, ev_one] at hU'
  have hneg : (curveL φ α A1 A2 A3 A4 A6).toAffine.negY (evalL φ α X1) (evalL φ α Y1) =
      -evalL φ α Y1 - evalL φ α A1 * evalL φ α X1 - evalL φ α A3 := by
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    rw [negY, e1, e3]
  have hy : evalL φ α Y1 ≠ (curveL φ α A1 A2 A3 A4 A6).toAffine.negY (evalL φ α X1) (evalL φ α Y1) := by
    intro e; rw [hneg] at e; rw [← e, sub_self, mul_zero] at hU'; exact zero_ne_one hU'
  have hL' := ev_eq_of_eqModL hF hL
  rw [evalL_mulModL hF, evalL_subL, ev_negYL hF, evalL_subL, evalL_addL, evalL_addL, evalL_smulL,
    evalL_smulL, evalL_mulModL hF, evalL_mulModL hF, evalL_mulModL hF] at hL'
  have hsl : (curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X1) (evalL φ α Y1) (evalL φ α Y1) =
      evalL φ α L := by
    rw [slope_of_Y_ne rfl hy, hneg]
    have hd : evalL φ α Y1 - (-evalL φ α Y1 - evalL φ α A1 * evalL φ α X1 - evalL φ α A3) ≠ 0 := by
      intro e; rw [e, mul_zero] at hU'; exact zero_ne_one hU'
    rw [div_eq_iff hd]
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    simp only [map_ofNat] at hL'
    rw [e1, e2, e4]
    linear_combination -hL'
  have hX' := ev_eq_of_eqModL hF hX
  rw [ev_addXL hF] at hX'
  have hY' := ev_eq_of_eqModL hF hY
  rw [ev_negYL hF, ev_negAddYL hF] at hY'
  have hxe : evalL φ α X3 = (curveL φ α A1 A2 A3 A4 A6).toAffine.addX (evalL φ α X1) (evalL φ α X1)
      ((curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X1) (evalL φ α Y1) (evalL φ α Y1)) := by
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    rw [hsl, hX', addX, e1, e2]
  have hye : evalL φ α Y3 = (curveL φ α A1 A2 A3 A4 A6).toAffine.addY (evalL φ α X1) (evalL φ α X1) (evalL φ α Y1)
      ((curveL φ α A1 A2 A3 A4 A6).toAffine.slope (evalL φ α X1) (evalL φ α X1) (evalL φ α Y1) (evalL φ α Y1)) := by
    obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
    rw [hsl, hY', hX', addY, negAddY, negY, addX, e1, e2, e3]
  have h3 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X3) (evalL φ α Y3) := by
    rw [hxe, hye]; exact nonsingular_add h1 h1 (fun hxy => hy hxy.2)
  refine ⟨h3, ?_⟩
  rw [Point.add_self_of_Y_ne hy]
  simp only [Point.some.injEq]
  exact ⟨hxe.symm, hye.symm⟩

/-- A negation check. -/
lemma neg_step {X Y X' Y' : List ℚ}
    (h1 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X) (evalL φ α Y))
    (h2 : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X') (evalL φ α Y'))
    (h : negOK F A1 A3 X Y X' Y' = true) :
    Point.some _ _ h2 = -Point.some _ _ h1 := by
  simp only [negOK, Bool.and_eq_true] at h
  obtain ⟨hX, hY⟩ := h
  have hX' := ev_eq_of_eqModL hF hX
  have hY' := ev_eq_of_eqModL hF hY
  rw [ev_negYL hF] at hY'
  rw [Point.neg_some]
  simp only [Point.some.injEq]
  refine ⟨hX', ?_⟩
  obtain ⟨e1, e2, e3, e4, e6⟩ := curveL_a φ α A1 A2 A3 A4 A6
  rw [hY', negY, e1, e3]

/-! ## Multiples of a point -/

variable {P : (curveL φ α A1 A2 A3 A4 A6).toAffine.Point}

/-- `k • P` is the affine point `(ev X, ev Y)`. -/
def IsMul (P : (curveL φ α A1 A2 A3 A4 A6).toAffine.Point) (k : ℕ) (X Y : List ℚ) : Prop :=
  ∃ h : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X) (evalL φ α Y), k • P = Point.some _ _ h

omit hF in
lemma isMul_one {X Y : List ℚ} (h : (curveL φ α A1 A2 A3 A4 A6).toAffine.Nonsingular (evalL φ α X) (evalL φ α Y)) :
    IsMul (Point.some _ _ h) 1 X Y := ⟨h, one_nsmul _⟩

lemma isMul_chord {a b c : ℕ} {X1 Y1 X2 Y2 X3 Y3 L U : List ℚ} (habc : a + b = c)
    (ha : IsMul P a X1 Y1) (hb : IsMul P b X2 Y2)
    (h : chordOK F A1 A2 A3 X1 Y1 X2 Y2 X3 Y3 L U = true) : IsMul P c X3 Y3 := by
  obtain ⟨h1, e1⟩ := ha
  obtain ⟨h2, e2⟩ := hb
  obtain ⟨h3, e3⟩ := chord_step hF h1 h2 h
  exact ⟨h3, by rw [← habc, add_nsmul, e1, e2, e3]⟩

lemma isMul_tangent {a c : ℕ} {X1 Y1 X3 Y3 L U : List ℚ} (hac : a + a = c)
    (ha : IsMul P a X1 Y1) (h : tangentOK F A1 A2 A3 A4 X1 Y1 X3 Y3 L U = true) :
    IsMul P c X3 Y3 := by
  obtain ⟨h1, e1⟩ := ha
  obtain ⟨h3, e3⟩ := tangent_step hF h1 h
  exact ⟨h3, by rw [← hac, add_nsmul, e1, e3]⟩

lemma nsmul_eq_zero_of_neg {a b c : ℕ} {X Y X' Y' : List ℚ} (habc : a + b = c)
    (ha : IsMul P a X Y) (hb : IsMul P b X' Y') (h : negOK F A1 A3 X Y X' Y' = true) :
    c • P = 0 := by
  obtain ⟨h1, e1⟩ := ha
  obtain ⟨h2, e2⟩ := hb
  rw [← habc, add_nsmul, e1, e2, neg_step hF h1 h2 h, add_neg_cancel]

end Field

end Paper57.Stage2.Examples
