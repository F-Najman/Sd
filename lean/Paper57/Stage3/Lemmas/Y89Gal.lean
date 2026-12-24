import Paper57.Stage3.Lemmas.Y89

/-!
# Paper 57, Stage 3, track B: `lem:Y89`, the Galois-theoretic form of the Weil pairing step

`Y89.lean` takes the paper's moduli/Weil pairing step in the form "`K = ℚ(y)` contains
`ℚ(ζ₈₉)^U`" (`Y89Inputs.weil`). Here that step is narrowed to its Galois-theoretic content, the
paper's sentence

> As the Weil pairing is compatible with isomorphisms and with the action of `Gal(ℚ̄/K)`, it follows
> that `σ(ζ) = ζ^u` for some `u ∈ U`. So `K` contains the subfield of `ℚ(ζ₈₉)` fixed by `U` […]

(`Y89GInputs.weilGal`: for `K` embedded in `ℚ̄ = AlgebraicClosure ℚ`, there is a primitive `89`-th
root of unity `ζ ∈ ℚ̄` with `σ(ζ) = ζ^u`, `u ∈ U`, for every `σ ∈ Gal(ℚ̄/ℚ)` fixing `K`), and the
step "so `K` contains `ℚ(ζ₈₉)^U`" is proved with mathlib (`embed_K89`): the embedding
`φ : ℚ(ζ₈₉) → ℚ̄`, `ζ₈₉ ↦ ζ`, satisfies `σ ∘ φ = φ ∘ τ_u` with `τ_u ∈ H89`, so `φ(ℚ(ζ₈₉)^U)` is
fixed by `Gal(ℚ̄/K)`, hence contained in `K` by infinite Galois theory
(`InfiniteGalois.fixedField_fixingSubgroup`; `ℚ̄/ℚ` is Galois). `Y89GInputs.toY89Inputs` then
gives `Y89Inputs`, and `Y89_of_gal` the Stage 2 field `LemY.Y89`.
-/

namespace Paper57.Stage3.Lemmas.Y89

open Polynomial IntermediateField Paper57.Stage2 Paper57.Stage2.Global

/-- `ℚ̄` -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- The power basis `1, ζ₈₉, …` of `ℚ(ζ₈₉)`. -/
noncomputable def pb89 : PowerBasis ℚ L89 :=
  (IsCyclotomicExtension.zeta_spec 89 ℚ L89).powerBasis ℚ

theorem pb89_gen : pb89.gen = IsCyclotomicExtension.zeta 89 ℚ L89 :=
  (IsCyclotomicExtension.zeta_spec 89 ℚ L89).powerBasis_gen ℚ

theorem aeval_minpoly_pb89 {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 89) :
    aeval ζ (minpoly ℚ pb89.gen) = 0 := by
  rw [pb89_gen, ← cyclotomic_eq_minpoly_rat (IsCyclotomicExtension.zeta_spec 89 ℚ L89)
    (by norm_num), cyclotomic_eq_minpoly_rat hζ (by norm_num)]
  exact minpoly.aeval ℚ ζ

/-- The embedding `ℚ(ζ₈₉) → ℚ̄`, `ζ₈₉ ↦ ζ`. -/
noncomputable def phi89 {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 89) : L89 →ₐ[ℚ] Qbar :=
  pb89.lift ζ (aeval_minpoly_pb89 hζ)

theorem phi89_zeta {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 89) :
    phi89 hζ (IsCyclotomicExtension.zeta 89 ℚ L89) = ζ := by
  rw [← pb89_gen]; exact pb89.lift_gen _ _

/-- If `σ(ζ) = ζ^u` with `u ∈ U`, then `σ` fixes `φ(x)` for every `x ∈ ℚ(ζ₈₉)^U`. -/
theorem sigma_phi89 {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 89) (σ : Qbar ≃ₐ[ℚ] Qbar)
    {u : (ZMod 89)ˣ} (hu : u ∈ U89) (hσ : σ ζ = ζ ^ (u : ZMod 89).val) (x : K89) :
    σ (phi89 hζ x) = phi89 hζ x := by
  set τ : Gal(L89/ℚ) := galEquiv.symm u with hτ
  have hcomp : (σ : Qbar →ₐ[ℚ] Qbar).comp (phi89 hζ) = (phi89 hζ).comp (τ : L89 →ₐ[ℚ] L89) := by
    apply pb89.algHom_ext
    rw [pb89_gen, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
      phi89_zeta, hσ, hτ, galEquiv, IsCyclotomicExtension.autEquivPow_symm_apply_zeta, map_pow,
      phi89_zeta]
  have hτH : τ ∈ H89 := ⟨u, hu, rfl⟩
  have hx : τ (x : L89) = x := (mem_fixedField_iff _ _).mp x.2 τ hτH
  calc σ (phi89 hζ x) = ((σ : Qbar →ₐ[ℚ] Qbar).comp (phi89 hζ)) x := rfl
    _ = ((phi89 hζ).comp (τ : L89 →ₐ[ℚ] L89)) x := by rw [hcomp]
    _ = phi89 hζ x := by rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hx]

/-- **"So `K` contains the subfield of `ℚ(ζ₈₉)` fixed by `U`"**: if a field `K ⊆ ℚ̄` (given by an
embedding `e`) is such that every `σ ∈ Gal(ℚ̄/K)` acts on a primitive `89`-th root of unity `ζ` by
`ζ ↦ ζ^u` with `u ∈ U`, then `ℚ(ζ₈₉)^U` embeds in `K` over `ℚ`. -/
theorem embed_K89 {K : Type*} [Field K] [Algebra ℚ K] (e : K →ₐ[ℚ] Qbar) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ 89)
    (h : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∀ k : K, σ (e k) = e k) →
      ∃ u ∈ U89, σ ζ = ζ ^ (u : ZMod 89).val) :
    Nonempty (K89 →ₐ[ℚ] K) := by
  have hmem : ∀ x : K89, phi89 hζ x ∈ e.range := by
    intro x
    have hfix : phi89 hζ x ∈ fixedField e.fieldRange.fixingSubgroup := by
      rw [mem_fixedField_iff]
      intro σ hσ
      have hσK : ∀ k : K, σ (e k) = e k := fun k =>
        (mem_fixingSubgroup_iff _ _).mp hσ (e k) (AlgHom.mem_fieldRange.mpr ⟨k, rfl⟩)
      obtain ⟨u, hu, hu'⟩ := h σ hσK
      exact sigma_phi89 hζ σ hu hu' x
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hfix
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp hfix
    exact ⟨k, hk⟩
  exact ⟨(AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp
    (((phi89 hζ).comp (K89.val)).codRestrict e.range hmem)⟩

/-- Data for the Galois form: an embedding `ℚ(y) → ℚ̄` for each closed point `y` of `Y` (the residue
field of a geometric point above `y`). -/
structure Y89GData {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the data of `Y89Data` -/
  D : Y89Data Q2
  /-- an embedding `ℚ(y) → ℚ̄` -/
  emb : ∀ y, D.res y →ₐ[ℚ] Qbar

/-- The narrower inputs of `lem:Y89`, Galois form: `Y89Inputs` with `weil` replaced by `weilGal`.
Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison. -/
structure Y89GInputs {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the data -/
  DG : Y89GData Q2
  /-- (M) `ℚ(y)` is a finite extension of `ℚ` -/
  res_fd : ∀ y, FiniteDimensional ℚ (DG.D.res y)
  /-- (M) `[ℚ(y) : ℚ] = deg y` -/
  res_deg : ∀ y, Module.finrank ℚ (DG.D.res y) = (Q2.XH 89).deg y
  /-- (E) Mazur `[mazur78, Theorem 1]`: `X₀(89)` has no non-cuspidal rational point -/
  mazur89 : ¬ (Q2.X0 89).HasNoncuspRational
  /-- (E) `[NajmanVukorepa, Section 9.4]`: every non-cuspidal quadratic point of `X₀(89)` maps to a
  rational point of `X₀(89)/w₈₉` -/
  nv : ∀ x : (Q2.X0 89).Cl, ¬ (Q2.X0 89).IsCusp x → (Q2.X0 89).deg x = 2 →
    DG.D.X0plus.deg (DG.D.wq x) = 1
  /-- (O, the paper's moduli/Weil pairing step up to "`σ(ζ) = ζ^u`", with `lem:CM` and the moduli
  interpretation (M) folded in) let `y` be a non-cuspidal quadratic point of `Y`, `K = ℚ(y)`,
  whose image `x` on `X₀(89)` is quadratic and maps to a rational point of `X₀(89)/w₈₉`, so
  `x^τ = w₈₉ x`; with `y = (E, 𝒫)`, `y^τ = (E/C, 𝒬)` and `ζ = ⟨P, Q⟩ = e₈₉(P, T)` (`φ(T) = Q`),
  the compatibility of the Weil pairing with isomorphisms and with `Gal(ℚ̄/K)` (and the fact that
  the only automorphisms preserving `C`, resp. `φ(E[89])`, are `±1`, by `lem:CM`) gives
  `σ(ζ) = ζ^u` with `u ∈ U` for every `σ ∈ Gal(ℚ̄/K)` (`K` embedded in `ℚ̄` by `emb y`) -/
  weilGal : ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → (Q2.XH 89).deg y = 2 →
    (Q2.X0 89).deg ((Q2.rhoH 89).f y) = 2 → DG.D.X0plus.deg (DG.D.wq ((Q2.rhoH 89).f y)) = 1 →
      ∃ ζ : Qbar, IsPrimitiveRoot ζ 89 ∧ ∀ σ : Qbar ≃ₐ[ℚ] Qbar,
        (∀ k : DG.D.res y, σ (DG.emb y k) = DG.emb y k) → ∃ u ∈ U89, σ ζ = ζ ^ (u : ZMod 89).val

/-- `Y89Inputs` from the Galois form (the field `weil` by `embed_K89`). -/
def Y89GInputs.toY89Inputs {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : Y89GInputs Q2) :
    Y89Inputs Q2 where
  D := I.DG.D
  res_fd := I.res_fd
  res_deg := I.res_deg
  mazur89 := I.mazur89
  nv := I.nv
  weil y hnc hy hx hw := by
    obtain ⟨ζ, hζ, h⟩ := I.weilGal y hnc hy hx hw
    exact embed_K89 (I.DG.emb y) hζ h

/-- **`lem:Y89`** (the Stage 2 field `LemY.Y89`) from the Galois form of the inputs. -/
theorem Y89_of_gal {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (hQ : X1QuotLink Q2)
    (I : Y89GInputs Q2) :
    ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → 3 ≤ (Q2.XH 89).deg y :=
  Y89_of hQ I.toY89Inputs

end Paper57.Stage3.Lemmas.Y89
