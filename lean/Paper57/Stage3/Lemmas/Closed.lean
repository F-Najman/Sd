import Paper57.Stage2.Global.RankZero

/-!
# Paper 57, Stage 3, track B: `lem:closed`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, `lem:closed`:

> Let `X` be a curve over a field `F`, and let `D₁` and `D₂` be effective divisors of degree `d` on
> `X`, defined over `F`, such that `D₁ ∼ D₂`. If `gon_F X > d`, then `D₁ = D₂`.

(The paper gives no proof: if `D₁ ≠ D₂`, a function `f` with `div f = D₁ - D₂` is non-constant, and
its degree is the degree of its polar divisor, which is at most `deg D₂ = d`.)

* `closed_abs`: the lemma for an abstract curve with function field data (`FnCurve`: the orders
  `ord f x` of the functions `f ∈ F(X)^×` at the closed points, the polar divisors, the degrees of the
  functions as maps to `ℙ¹`), from the (M) facts that constants have no zeros or poles, that the polar
  divisor is the negative part of `div f`, that `gon` is the minimal degree of a non-constant
  function (definition), and the (E) fact `deg f = deg (div f)_∞` (`[Hartshorne, Proposition II.6.9]`,
  `[Silverman, Proposition II.2.6 a)]`).
* `closed_of`: the Stage 2 field `GlobalCoreBase.closed` (= `StabInputs.closed`) for `X₁(p)`, from
  `ClosedInputs X P gon`, which adds the (M) link between equality of classes in `P.Pic p` and
  linear equivalence over `ℚ`.
-/

namespace Paper57.Stage3.Lemmas.Closed

open Paper57.Stage2 Paper57.Stage2.Global

/-- A curve over a field `F` through its closed points and its function field: for `f ∈ F(X)^×`, the
order `ord f x` at a closed point `x`, the polar divisor `pole f` (an effective divisor), the degree
`fdeg f` of `f : X → ℙ¹`, and whether `f` is constant. -/
structure FnCurve : Type 1 where
  /-- closed points -/
  Cl : Type
  /-- their degree -/
  deg : Cl → ℕ
  /-- `F(X)^×` -/
  Fn : Type
  /-- `ord_x f` -/
  ord : Fn → Cl → ℤ
  /-- the polar divisor `(div f)_∞` -/
  pole : Fn → Multiset Cl
  /-- the degree of `f : X → ℙ¹` -/
  fdeg : Fn → ℕ
  /-- `f` is constant -/
  IsConst : Fn → Prop

open Classical in
/-- The facts about the function field used in `lem:closed`, with `gon = gon_F X`. -/
structure FnCurve.Link (C : FnCurve) (gon : ℕ) : Prop where
  /-- (M) constants have no zeros or poles -/
  ord_const : ∀ f, C.IsConst f → ∀ x, C.ord f x = 0
  /-- (M) the polar divisor is the negative part of `div f` -/
  pole_count : ∀ f x, (C.pole f).count x = (-(C.ord f x)).toNat
  /-- (E) the degree of a non-constant `f : X → ℙ¹` is the degree of its polar divisor
  (`[Hartshorne, Proposition II.6.9]`, `[Silverman, Proposition II.2.6 a)]`) -/
  fdeg_pole : ∀ f, ¬ C.IsConst f → C.fdeg f = ((C.pole f).map C.deg).sum
  /-- (M, the definition of the gonality) every non-constant `f ∈ F(X)` has degree `≥ gon_F X` -/
  gon_le : ∀ f, ¬ C.IsConst f → gon ≤ C.fdeg f

open Classical in
/-- **`lem:closed`** for an abstract curve: if `div f = D₁ - D₂` for effective divisors `D₁`, `D₂`
and `deg D₂ < gon`, then `D₁ = D₂`. -/
theorem closed_abs {C : FnCurve} {gon : ℕ} (hC : C.Link gon)
    (D₁ D₂ : Multiset C.Cl) (f : C.Fn)
    (hf : ∀ x, C.ord f x = (D₁.count x : ℤ) - D₂.count x)
    (hgon : (D₂.map C.deg).sum < gon) : D₁ = D₂ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, D₁.count x ≠ D₂.count x := by
    by_contra h
    push Not at h
    exact hne (Multiset.ext.mpr h)
  have hnc : ¬ C.IsConst f := by
    intro hc
    have := hC.ord_const f hc x
    rw [hf] at this
    omega
  have hle : C.pole f ≤ D₂ := by
    rw [Multiset.le_iff_count]
    intro y
    rw [hC.pole_count, hf]
    omega
  have hsum : ((C.pole f).map C.deg).sum ≤ (D₂.map C.deg).sum := by
    obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.mp hle
    rw [Multiset.map_add, Multiset.sum_add]
    omega
  have := hC.gon_le f hnc
  rw [hC.fdeg_pole f hnc] at this
  omega

/-- The function fields of the curves `X₁(p)` over `ℚ` (data). -/
structure ClosedData (X : X1Model) : Type 1 where
  /-- `ℚ(X₁(p))^×` -/
  Fn : ℕ → Type
  /-- `ord_x f` -/
  ord : {p : ℕ} → Fn p → X.Cl p → ℤ
  /-- the polar divisor -/
  pole : {p : ℕ} → Fn p → Multiset (X.Cl p)
  /-- the degree of `f : X₁(p) → ℙ¹` -/
  fdeg : {p : ℕ} → Fn p → ℕ
  /-- `f` is constant -/
  IsConst : {p : ℕ} → Fn p → Prop

/-- `X₁(p)` as an `FnCurve`. -/
abbrev ClosedData.curve {X : X1Model} (D : ClosedData X) (p : ℕ) : FnCurve :=
  ⟨X.Cl p, X.deg, D.Fn p, D.ord, D.pole, D.fdeg, D.IsConst⟩

open Classical in
/-- The narrower inputs of `lem:closed` for `X₁(p)` over `ℚ`, for primes `p ≥ 5`, with C's divisor
classes `P` and the gonality datum `gon`. -/
structure ClosedInputs (X : X1Model) (P : X1Pic X) (gon : ℕ → ℕ) : Type 1 where
  /-- the data -/
  D : ClosedData X
  /-- (M), (E), see `FnCurve.Link` (with `gon p = gon_ℚ X₁(p)`) -/
  link : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (D.curve p).Link (gon p)
  /-- (M) equality of the classes of two effective divisors over `ℚ` in `Pic p` is linear
  equivalence over `ℚ` (`X₁(p)` has a rational point, so `Pic(X₁(p))(ℚ)` is the group of divisors
  over `ℚ` modulo principal divisors of functions in `ℚ(X₁(p))`) -/
  lin_equiv : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
    P.divCls D₁ = P.divCls D₂ → ∃ f : D.Fn p, ∀ x, D.ord f x = (D₁.count x : ℤ) - D₂.count x

/-- **The Stage 2 field `GlobalCoreBase.closed`** (`lem:closed` for `X₁(p)` over `ℚ`). -/
theorem closed_of {X : X1Model} {P : X1Pic X} {gon : ℕ → ℕ} (I : ClosedInputs X P gon) :
    ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂ := by
  intro p hp h5 D₁ D₂ hdeg hcls hgon
  obtain ⟨f, hf⟩ := I.lin_equiv hp h5 D₁ D₂ hcls
  refine closed_abs (C := I.D.curve p) (I.link hp h5) D₁ D₂ f hf ?_
  change X.divDeg D₂ < gon p
  omega

end Paper57.Stage3.Lemmas.Closed
