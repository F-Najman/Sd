import Paper57.Stage3.Lemmas.FixedCM
import Paper57.Stage3.Lemmas.Y89Gal

/-!
# Paper 57, Stage 3, track F: the last step of `lem:CM` (`CMInputs.cm_field`)

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, proof of `lem:CM`:

> […] so `α` is defined over `F`. Hence `j(E) ∈ {0, 1728}`, and `α` acts on the invariant
> differential by a root of unity `ζ ∈ F` of order `3`, `4` or `6`, so the field `k = ℚ(ζ)` of complex
> multiplication of `E` is contained in `F`.

Track B assumed this step as the (E/O) field `FixedCM.CMInputs.cm_field`. This module proves exactly
that field type (theorem `cm_field_of`) from `CMFieldInputs D`. Data, for each geometric point
`y = (E, P)` of `X₁(p)` with `F = ℚ(x)`: the field `F` embedded in `ℚ̄` (the residue field of `x`,
through `y`), the realisation of track B's `Gal(ℚ̄/F)` in `Gal(ℚ̄/ℚ)`, and the map
`a : Aut(E) → ℚ̄`, `α^* ω = a_α ω` for an invariant differential `ω` of `E/F`. Inputs:

* (M) track B's `Gal(ℚ̄/F)` is all of the fixing subgroup of `F` in `Gal(ℚ̄/ℚ)`, and `a` is
  Galois-equivariant (`E` and `ω` are defined over `F`, so `(σα)^* ω = σ(a_α) ω` for `σ ∈ Gal(ℚ̄/F)`);
* (E) `[Silverman, Corollary III.5.6 (a), (b)]` (2nd ed., p. 80: `φ ↦ a_φ` is a ring homomorphism
  `End(E) → K̄` whose kernel consists of the inseparable endomorphisms, so it is injective in
  characteristic `0`) and `[Silverman, Corollary III.9.4]` (p. 102: in characteristic `0`, `End(E)` is
  `ℤ` or an order in an imaginary quadratic field), with (M) the definition of `CMIn`: for an
  automorphism `α ≠ ±1` of `E` (not in `ℤ`, as `deg [m] = m²`), the CM field `End(E) ⊗ ℚ` is
  `ℚ(a_α)` via `a`, so `a_α ∈ F` gives `CMIn y` (local copy `Silverman - The Arithmetic of
  Elliptic Curves.pdf`, PDF pages 98 and 120).

Proved here (the descent of the paper's sentence): if `α` is fixed by `Gal(ℚ̄/F)`, then `a_α ∈ ℚ̄` is
fixed by the fixing subgroup of `F`, hence lies in `F` by infinite Galois theory
(`InfiniteGalois.fixedField_fixingSubgroup` for `ℚ̄/ℚ`).
-/

namespace Paper57.Stage3.Leaves.CMField

open Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Lemmas Paper57.Stage3.Lemmas.Y89
  IntermediateField

/-- The data of the last step of `lem:CM`, for the data `D` of track B's `CMInputs`. -/
structure CMFieldData {X : X1Model} {G : X1Geom X} (D : FixedCM.CMData G) : Type 1 where
  /-- `F = ℚ(x)` embedded in `ℚ̄` (through the geometric point `y` above `x`) -/
  F : {p : ℕ} → G.Pt p → IntermediateField ℚ Qbar
  /-- track B's `Gal(ℚ̄/F)` realised in `Gal(ℚ̄/ℚ)` -/
  gq : {p : ℕ} → (y : G.Pt p) → D.GalF y → (Qbar ≃ₐ[ℚ] Qbar)
  /-- `a : Aut(E) → ℚ̄`, `α^* ω = a_α ω` for an invariant differential `ω` of `E/F` -/
  aw : {p : ℕ} → (y : G.Pt p) → D.Aut y → Qbar

/-- The narrower inputs replacing `FixedCM.CMInputs.cm_field`. Categories: (E) external theorem, (M)
model comparison. -/
structure CMFieldInputs {X : X1Model} {G : X1Geom X} (D : FixedCM.CMData G) : Type 1 where
  /-- the data -/
  C : CMFieldData D
  /-- (M) every `τ ∈ Gal(ℚ̄/ℚ)` fixing `F` comes from track B's `Gal(ℚ̄/F)` -/
  gq_surj : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) →
    ∀ τ ∈ (C.F y).fixingSubgroup, ∃ σ, C.gq y σ = τ
  /-- (M) `a` is Galois-equivariant: `a_{σ(α)} = σ(a_α)` for `σ ∈ Gal(ℚ̄/F)` (`E` and `ω` are
  defined over `F`) -/
  aw_gal : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) → ∀ σ α,
    C.aw y (D.galA y σ α) = C.gq y σ (C.aw y α)
  /-- (E) `[Silverman, Corollary III.5.6 (a), (b)]` (`a` is an injective ring homomorphism on
  `End(E)` in characteristic `0`) and `[Silverman, Corollary III.9.4]` (`End(E) ⊗ ℚ` is `ℚ` or
  imaginary quadratic), with (M) the definition of `CMIn`: for an automorphism `α ≠ ±1` of `E`, the CM
  field of `E` is `ℚ(a_α)`; if `a_α ∈ F`, it is contained in `F`, i.e. `CMIn y`. This is essentially the
  replaced field `cm_field`: only the Galois descent `a_α ∈ F` is proved (Stage 3 review of track F, S3);
  like the original, it has no `p.Prime → 5 ≤ p` guard (S7) -/
  cmIn_of : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) → ∀ α : D.Aut y, α ≠ 1 → α ≠ D.neg1 y →
    C.aw y α ∈ C.F y → G.CMIn y

/-- **The field `FixedCM.CMInputs.cm_field`** (exactly its type, for the data `D`), from
`CMFieldInputs D`: the descent `a_α ∈ F` by infinite Galois theory. -/
theorem cm_field_of {X : X1Model} {G : X1Geom X} {D : FixedCM.CMData G} (I : CMFieldInputs D) :
    ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) →
      (∃ α : D.Aut y, α ≠ 1 ∧ α ≠ D.neg1 y ∧ ∀ σ, D.galA y σ α = α) → G.CMIn y := by
  intro p y hnc ⟨α, h1, hneg, hfix⟩
  refine I.cmIn_of y hnc α h1 hneg ?_
  have hmem : I.C.aw y α ∈ fixedField (I.C.F y).fixingSubgroup := by
    rw [mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, rfl⟩ := I.gq_surj y hnc τ hτ
    rw [← I.aw_gal y hnc σ α, hfix σ]
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem

end Paper57.Stage3.Leaves.CMField
