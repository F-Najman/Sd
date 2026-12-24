import Mathlib
import Paper57.Stage2.Global.Geom

/-!
# Paper 57, Stage 3, track B: `lem:Y89`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/06_exceptions.tex`, `lem:Y89`:

> Let `Y = X₁(89)/⟨2⟩`, where `⟨2⟩` has order `11`. Then every non-cuspidal point of `Y` has degree
> at least `3`.

The paper's proof: let `U ⊆ 𝔽₈₉^×` be the preimage of `⟨2⟩`, of order `22`. `X₀(89)` has no
non-cuspidal rational point (Mazur), so neither has `Y`. If `y` is a non-cuspidal quadratic point
with `K = ℚ(y)`, its image `x` on `X₀(89)` is quadratic, and by `[NajmanVukorepa, Section 9.4]` it
maps to a rational point of `X₀(89)/w₈₉`. The moduli interpretation, `lem:CM` and the Weil pairing
then show that `σ(ζ) = ζ^u` with `u ∈ U` for every `σ ∈ Gal(ℚ̄/K)`, so `K` contains the subfield of
`ℚ(ζ₈₉)` fixed by `U`, which has degree `88/22 = 4`: a contradiction.

This module proves:
* **the field-theoretic end genuinely, with mathlib's cyclotomic fields**: `U89 = ⟨-2⟩ ⊆ (ℤ/89)^×`
  has order `22` (`card_U89`, by `decide`), it is the preimage of `⟨2⟩` (`U89_eq_preimage`), and the
  subfield `K89 = ℚ(ζ₈₉)^U` (fixed by the image `H89` of `U89` in `Gal(ℚ(ζ₈₉)/ℚ) ≅ (ℤ/89)^×`) has
  degree `4` over `ℚ` (`finrank_K89`); hence it embeds in no field of degree `≤ 2`
  (`K89_not_embed`);
* **the Stage 2 field `LemY.Y89`** (`Y89_of`) from the narrower inputs `Y89Inputs`: (E) Mazur at
  `89`, (E) `[NajmanVukorepa, Section 9.4]` on the quadratic points of `X₀(89)`, (O) the paper's
  moduli/Weil pairing step (its conclusion: `K89` embeds in the residue field), and (M) the residue
  fields of the closed points of `Y` (degree `[ℚ(y) : ℚ] = deg y`).
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Lemmas.Y89

open Polynomial IntermediateField Paper57.Stage2 Paper57.Stage2.Global

/-! ## The field-theoretic end (genuine, mathlib) -/

/-- `ℚ(ζ₈₉)` -/
abbrev L89 : Type := CyclotomicField 89 ℚ

instance : NeZero ((89 : ℕ) : ℚ) := ⟨by norm_num⟩

instance cyc89 : IsCyclotomicExtension {89} ℚ L89 := CyclotomicField.isCyclotomicExtension 89 ℚ

theorem irr89 : Irreducible (cyclotomic 89 ℚ) := cyclotomic.irreducible_rat (by norm_num)

/-- `Gal(ℚ(ζ₈₉)/ℚ) ≅ (ℤ/89)^×`, `σ ↦ u` with `σ(ζ) = ζ^u` (mathlib's `autEquivPow`). -/
noncomputable def galEquiv : Gal(L89/ℚ) ≃* (ZMod 89)ˣ :=
  IsCyclotomicExtension.autEquivPow L89 irr89

/-- `2 ∈ (ℤ/89)^×`. -/
def two89 : (ZMod 89)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

/-- `U = ⟨-2⟩ ⊆ (ℤ/89)^×`. -/
def U89 : Subgroup (ZMod 89)ˣ := Subgroup.zpowers (-two89)

/-- The image of `U` in `Gal(ℚ(ζ₈₉)/ℚ)`. -/
noncomputable def H89 : Subgroup Gal(L89/ℚ) := U89.map galEquiv.symm.toMonoidHom

/-- `ℚ(ζ₈₉)^U`, the subfield of `ℚ(ζ₈₉)` fixed by `U`. -/
noncomputable abbrev K89 : IntermediateField ℚ L89 := fixedField H89

set_option maxRecDepth 10000 in
theorem orderOf_neg_two : orderOf (-two89) = 22 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  decide

/-- `#U = 22`. -/
theorem card_U89 : Nat.card U89 = 22 := by
  rw [U89, Nat.card_zpowers, orderOf_neg_two]

set_option maxRecDepth 10000 in
theorem U89_check1 : ∀ k < 22, ∃ j < 11, (-two89) ^ k = two89 ^ j ∨ (-two89) ^ k = -two89 ^ j := by
  decide

set_option maxRecDepth 10000 in
theorem U89_check2 : ∀ j < 11, (∃ k < 22, (-two89) ^ k = two89 ^ j) ∧
    ∃ k < 22, (-two89) ^ k = -two89 ^ j := by
  decide

/-- `U` is the preimage of `⟨2⟩ ⊆ Δ(89)`: its elements are the `±2^j`, and `2` has order `11`
(`gonality/verify_medium.py` lines 187-188). -/
theorem U89_eq_preimage (u : (ZMod 89)ˣ) :
    u ∈ U89 ↔ ∃ j < 11, u = two89 ^ j ∨ u = -two89 ^ j := by
  rw [U89, mem_zpowers_iff_mem_range_orderOf, orderOf_neg_two, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact U89_check1 k (Finset.mem_range.mp hk)
  · rintro ⟨j, hj, rfl | rfl⟩
    · obtain ⟨k, hk, he⟩ := (U89_check2 j hj).1
      exact ⟨k, Finset.mem_range.mpr hk, he⟩
    · obtain ⟨k, hk, he⟩ := (U89_check2 j hj).2
      exact ⟨k, Finset.mem_range.mpr hk, he⟩

theorem orderOf_two89 : orderOf two89 = 11 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

theorem finrank_L89 : Module.finrank ℚ L89 = 88 := by
  rw [IsCyclotomicExtension.finrank L89 irr89, Nat.totient_prime (by norm_num)]

theorem card_H89 : Nat.card H89 = 22 := by
  rw [H89, ← card_U89]
  exact Nat.card_congr (Subgroup.equivMapOfInjective U89 _ galEquiv.symm.injective).symm.toEquiv

/-- **`[ℚ(ζ₈₉)^U : ℚ] = 88/22 = 4`.** -/
theorem finrank_K89 : Module.finrank ℚ K89 = 4 := by
  have h1 := finrank_fixedField_eq_card H89
  rw [card_H89] at h1
  have h2 := Module.finrank_mul_finrank ℚ K89 L89
  rw [h1, finrank_L89] at h2
  omega

/-- **`ℚ(ζ₈₉)^U` is contained in no field of degree `≤ 2`.** -/
theorem K89_not_embed (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K ≤ 2) (f : K89 →ₐ[ℚ] K) : False := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.toRingHom.injective
  rw [finrank_K89] at h
  omega

/-! ## The data and the inputs -/

/-- Abstract data for `lem:Y89`, on `Y = Q2.XH 89` (C's `X_H` with `H = ⟨2⟩`): the residue fields
`ℚ(y)` of the closed points of `Y`, the curve `X₀⁺(89) = X₀(89)/w₈₉` and the quotient map on closed
points. -/
structure Y89Data {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the residue field `ℚ(y)` of a closed point `y` of `Y` -/
  res : (Q2.XH 89).Cl → Type
  [resField : ∀ y, Field (res y)]
  [resAlg : ∀ y, Algebra ℚ (res y)]
  /-- `X₀⁺(89) = X₀(89)/w₈₉` (free data: no (M) link ties `X0plus`, `wq` to the quotient by `w₈₉`;
  they only connect the input `nv` with the hypothesis of `weilGal`, Stage 3 review of track B,
  should-fix 6) -/
  X0plus : GCurve G.Γ
  /-- the quotient map `X₀(89) → X₀⁺(89)` on closed points -/
  wq : (Q2.X0 89).Cl → X0plus.Cl

attribute [instance] Y89Data.resField Y89Data.resAlg

/-- The narrower inputs of `lem:Y89`, over C's quotient model `Q2` (with `Q2.gH 89 = 2`).
Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison. -/
structure Y89Inputs {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the data -/
  D : Y89Data Q2
  /-- (M) `ℚ(y)` is a finite extension of `ℚ` -/
  res_fd : ∀ y, FiniteDimensional ℚ (D.res y)
  /-- (M) `[ℚ(y) : ℚ] = deg y` -/
  res_deg : ∀ y, Module.finrank ℚ (D.res y) = (Q2.XH 89).deg y
  /-- (E) Mazur `[mazur78, Theorem 1]`: `X₀(89)` has no non-cuspidal rational point -/
  mazur89 : ¬ (Q2.X0 89).HasNoncuspRational
  /-- (E) `[NajmanVukorepa, Section 9.4]`: every non-cuspidal quadratic point of `X₀(89)` maps to a
  rational point of `X₀(89)/w₈₉` -/
  nv : ∀ x : (Q2.X0 89).Cl, ¬ (Q2.X0 89).IsCusp x → (Q2.X0 89).deg x = 2 →
    D.X0plus.deg (D.wq x) = 1
  /-- (O, the paper's moduli/Weil pairing step, with `lem:CM` and the moduli interpretation (M)
  folded in) let `y` be a non-cuspidal quadratic point of `Y`, `K = ℚ(y)`, whose image `x` on
  `X₀(89)` is quadratic and maps to a rational point of `X₀(89)/w₈₉`, so that `x^τ = w₈₉ x`. Write
  `y = (E, 𝒫)`, `𝒫` a `U`-orbit of points of order `89` generating `C`, and `y^τ = (E/C, 𝒬)` with
  `𝒬` a `U`-orbit of generators of `φ(E[89])`. The only automorphisms of `E` preserving `C` (of
  `E/C` preserving `φ(E[89])`) are `±1` (`lem:CM`, degree `≤ 22 < (89-1)/3`), so for
  `σ ∈ Gal(ℚ̄/K)` the Weil pairing `⟨P, Q⟩ = e₈₉(P, T)` (`φ(T) = Q`) gives `σ(ζ) = ζ^u`, `u ∈ U`.
  Conclusion: `K` contains `ℚ(ζ₈₉)^U`, i.e. `K89` embeds in `ℚ(y)` over `ℚ` -/
  weil : ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → (Q2.XH 89).deg y = 2 →
    (Q2.X0 89).deg ((Q2.rhoH 89).f y) = 2 → D.X0plus.deg (D.wq ((Q2.rhoH 89).f y)) = 1 →
      Nonempty (K89 →ₐ[ℚ] D.res y)

/-! ## `lem:Y89` -/

/-- **`lem:Y89`** (the Stage 2 field `LemY.Y89`): every non-cuspidal closed point of
`Y = X₁(89)/⟨2⟩` has degree at least `3`.

Proof (the paper's): let `y` be non-cuspidal of degree `≤ 2` and `x` its image on `X₀(89)`, which
is non-cuspidal of degree `≤ deg y`. By Mazur `deg x ≠ 1`, so `deg x = deg y = 2`. By
`[NajmanVukorepa, Section 9.4]` `x` maps to a rational point of `X₀(89)/w₈₉`, so by the Weil
pairing step `ℚ(ζ₈₉)^U` embeds in `ℚ(y)`, which has degree `2 < 4 = [ℚ(ζ₈₉)^U : ℚ]`. -/
theorem Y89_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (hQ : X1QuotLink Q2)
    (I : Y89Inputs Q2) :
    ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → 3 ≤ (Q2.XH 89).deg y := by
  intro y hnc
  by_contra hlt
  have hp : (89 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 89 := by norm_num
  have hYV := hQ.XH_valid hp h5
  have hX0 := hQ.X0_valid hp h5
  have hrv := hQ.rhoH_valid hp h5
  set x := (Q2.rhoH 89).f y with hx
  have hle : (Q2.X0 89).deg x ≤ (Q2.XH 89).deg y := GMap.deg_le hYV hX0 hrv y
  have hxnc : ¬ (Q2.X0 89).IsCusp x := fun hc => hnc (hrv.cusp_of y hc)
  have hx0 := hX0.deg_pos x
  have hx1 : (Q2.X0 89).deg x ≠ 1 := fun h1 => I.mazur89 ⟨x, h1, hxnc⟩
  have hx2 : (Q2.X0 89).deg x = 2 := by omega
  have hy2 : (Q2.XH 89).deg y = 2 := by omega
  obtain ⟨f⟩ := I.weil y hnc hy2 hx2 (I.nv x hxnc hx2)
  have := I.res_fd y
  exact K89_not_embed (I.D.res y) (by rw [I.res_deg, hy2]) f

end Paper57.Stage3.Lemmas.Y89
