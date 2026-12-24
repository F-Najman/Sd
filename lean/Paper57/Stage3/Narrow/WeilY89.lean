import Paper57.Stage3.Lemmas.Y89Gal

/-!
# Paper 57, Stage 3, track D: the Weil-pairing step of `lem:Y89` from narrower inputs

Manuscript `Overleaf manuscript` (d0a14d8), `sections/06_exceptions.tex`, proof of `lem:Y89`:

> For `P ∈ C` and `Q ∈ φ(E[89])` put `⟨P, Q⟩ = e₈₉(P, T)`, where `e₈₉` is the Weil pairing and
> `T ∈ E[89]` satisfies `φ(T) = Q`. […] So `ζ = ⟨P, Q⟩` is a primitive `89`-th root of unity for
> `P ∈ 𝒫` and `Q ∈ 𝒬`, and the values of `⟨ , ⟩` on `𝒫 × 𝒬` are the `ζ^u`, `u ∈ U`. Let
> `σ ∈ Gal(ℚ̄/K)`. As `σ(y) = y` and `σ(y^τ) = y^τ`, there are isomorphisms `ψ : σ(E) → E` with
> `ψ(σ(𝒫)) = 𝒫` and `ψ' : σ(E/C) → E/C` with `ψ'(σ(𝒬)) = 𝒬`. The isomorphism `σ(E/C) → E/C` induced
> by `ψ` maps `σ(φ(E[89]))` to `φ(E[89])`, so it is `±ψ'`, and as `-1 ∈ U`, it maps `σ(𝒬)` to `𝒬`.
> As the Weil pairing is compatible with isomorphisms and with the action of `Gal(ℚ̄/K)`, it follows
> that `σ(ζ) = ζ^u` for some `u ∈ U`.

This module proves the field `Y89GInputs.weilGal` (`Stage3/Lemmas/Y89Gal.lean`, category (O)) from
`WeilInputs DG` (theorem `weilGal_of`, exactly the field type), and `Y89GInputsB` (`Y89GInputs` with
`weilGal` replaced by `weil : WeilInputs DG`) with `Y89GInputsB.toY89GInputs`.

The model, for each `y` (data `WeilPt`): `E = E[89]` and `E' = (E/C)[89]` as `ℤ/89`-modules
(`(E, 𝒫)` a geometric point above `y`, `C = ⟨P⟩`), `φ : E[89] → (E/C)[89]`, `P ∈ 𝒫`, `Q ∈ 𝒬`,
`T` with `φ(T) = Q`, the Weil pairing `e = e₈₉ : E[89] × E[89] → ℚ̄`, and for `σ ∈ Gal(ℚ̄/ℚ)` the
`σ`-semilinear bijections `Ψ σ = ψ ∘ σ` of `E[89]`, `Ψ' σ = ψ' ∘ σ` of `(E/C)[89]`, and `χ σ = ψ̄ ∘ σ`
(`ψ̄ : σ(E/C) → E/C` induced by `ψ`), and the automorphisms of the curve `E/C` (`IsAut`).

Proved here: `ζ = e(P, T)` is a primitive `89`-th root of unity (bilinearity, alternation,
non-degeneracy, `E[89] = ⟨P, T⟩` from `dim E[89] = 2`, `P ≠ 0`, `φ(T) = Q ≠ 0`, `φ(P) = 0`); `χ σ` and
`Ψ' σ` differ by an automorphism `α` of `E/C` with `α(Q) ∈ ⟨Q⟩`, hence `α(Q) = ±Q` (`lem:CM`), hence
`χ σ (Q) ∈ U · Q` (`-1 ∈ U`); writing `Ψ σ (T) = cP + bT`, `σ(ζ) = e(aP, cP + bT) = ζ^{ab}` with
`ab ∈ U`.

Inputs: (M) the moduli interpretation of `y`, `y^τ` (`x^τ = w₈₉ x`), of `ψ`, `ψ'`, `ψ̄`; (E) the
properties of the Weil pairing (`[Silverman, Proposition III.8.1 (a)–(d), Proposition III.8.2]`) and `dim E[89] = 2`
(`[Silverman, III.6.4 (b)]`); (E/O) `lem:CM` for the point `(E/C, Q)` of `X₁(89)`.
-/

namespace Paper57.Stage3.Narrow.WeilY89

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Lemmas.Y89

instance : Fact (Nat.Prime 89) := ⟨by norm_num⟩

/-- `-1 ∈ U`. -/
theorem neg_one_mem_U89 : (-1 : (ZMod 89)ˣ) ∈ U89 :=
  (U89_eq_preimage (-1)).mpr ⟨0, by norm_num, Or.inr (by simp)⟩

/-- The data of the Weil-pairing step at one point `y` (see the module docstring). -/
structure WeilPt : Type 1 where
  /-- `E[89]` -/
  E : Type
  [grpE : AddCommGroup E]
  [modE : Module (ZMod 89) E]
  /-- `(E/C)[89]` -/
  E' : Type
  [grpE' : AddCommGroup E']
  [modE' : Module (ZMod 89) E']
  /-- the isogeny `φ : E → E/C` on `89`-torsion -/
  phi : E →ₗ[ZMod 89] E'
  /-- `P ∈ 𝒫` -/
  P : E
  /-- `T ∈ E[89]` with `φ(T) = Q` -/
  T : E
  /-- `Q ∈ 𝒬` -/
  Q : E'
  /-- the Weil pairing `e₈₉` on `E[89]` -/
  e : E → E → Qbar
  /-- `Ψ σ = ψ ∘ σ`, `ψ : σ(E) → E` the isomorphism with `ψ(σ(𝒫)) = 𝒫` (junk unless `σ` fixes `K`) -/
  Psi : (Qbar ≃ₐ[ℚ] Qbar) → E ≃+ E
  /-- `Ψ' σ = ψ' ∘ σ`, `ψ' : σ(E/C) → E/C` the isomorphism with `ψ'(σ(𝒬)) = 𝒬` -/
  Psi' : (Qbar ≃ₐ[ℚ] Qbar) → E' ≃+ E'
  /-- `χ σ = ψ̄ ∘ σ`, `ψ̄ : σ(E/C) → E/C` the isomorphism induced by `ψ` -/
  chi : (Qbar ≃ₐ[ℚ] Qbar) → E' ≃+ E'
  /-- `α` is the action on `(E/C)[89]` of an automorphism of the curve `E/C` over `ℚ̄` -/
  IsAut : (E' ≃+ E') → Prop

attribute [instance] WeilPt.grpE WeilPt.modE WeilPt.grpE' WeilPt.modE'

/-- The facts used at one point `y`, for the automorphisms `σ` with `Fix σ` (`σ` fixes `K = ℚ(y)`).
Categories: (E) external theorem, (E/O) a lemma of the paper used as a black box, (M) model link. -/
structure WeilPt.Valid (W : WeilPt) (Fix : (Qbar ≃ₐ[ℚ] Qbar) → Prop) : Prop where
  /-- (M) `P` has order `89` -/
  P_ne : W.P ≠ 0
  /-- (M) `Q` has order `89` -/
  Q_ne : W.Q ≠ 0
  /-- (M) `C = ⟨P⟩ ⊆ ker φ` -/
  phiP : W.phi W.P = 0
  /-- (M) the choice of `T`: `φ(T) = Q` -/
  phiT : W.phi W.T = W.Q
  /-- (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) -/
  fin_E : FiniteDimensional (ZMod 89) W.E
  /-- (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) -/
  finrank_E : Module.finrank (ZMod 89) W.E = 2
  /-- (M) `σ(y) = y`: `(σ(E), σ(𝒫)) ≅ (E, 𝒫)` via `ψ`, so `ψ(σ(P)) ∈ 𝒫 = U · P` -/
  psiP : ∀ σ, Fix σ → ∃ a : (ZMod 89)ˣ, a ∈ U89 ∧ W.Psi σ W.P = (a : ZMod 89) • W.P
  /-- (M) `σ(y^τ) = y^τ`, where `y^τ = (E/C, 𝒬)` with `𝒬 = U · Q` a `U`-orbit of generators of
  `φ(E[89])` (the moduli interpretation of `w₈₉` and `x^τ = w₈₉ x`, which follows from the
  hypotheses: `x` is quadratic with `ℚ(x) = K` and maps to a rational point of `X₀(89)/w₈₉`); so
  `ψ'(σ(Q)) ∈ 𝒬` -/
  psiQ : ∀ σ, Fix σ → ∃ b : (ZMod 89)ˣ, b ∈ U89 ∧ W.Psi' σ W.Q = (b : ZMod 89) • W.Q
  /-- (M) `ψ̄` is induced by `ψ`: `ψ̄ ∘ σ(φ) = φ ∘ ψ`, so `χ σ ∘ φ = φ ∘ Ψ σ` -/
  chi_phi : ∀ σ, Fix σ → ∀ S, W.chi σ (W.phi S) = W.phi (W.Psi σ S)
  /-- (M) `ψ̄ ∘ ψ'⁻¹` is an automorphism `α` of the curve `E/C` over `ℚ̄`, so `χ σ = α ∘ Ψ' σ`; `α`
  acts `ℤ/89`-linearly on `(E/C)[89]` -/
  chi_aut : ∀ σ, Fix σ → ∃ α : W.E' ≃+ W.E', W.IsAut α ∧ (∀ (c : ZMod 89) S', α (c • S') = c • α S') ∧
    ∀ S', W.chi σ S' = α (W.Psi' σ S')
  /-- (E/O) `lem:CM`, applied to the point `(E/C, Q)` of `X₁(89)` above `y^τ`, of degree at most
  `22 < (89 - 1)/3`: if an automorphism `α` of `E/C` maps `Q` to `cQ`, then `⟨c⟩` fixes `(E/C, Q)`,
  so `c = ±1` -/
  cm_fix : ∀ α, W.IsAut α → ∀ c : ZMod 89, α W.Q = c • W.Q → c = 1 ∨ c = -1
  /-- (E) the Weil pairing takes values in `μ₈₉` (`[Silverman, §III.8]`, `e_m : E[m] × E[m] → μ_m`) -/
  e_mu : ∀ S S', W.e S S' ^ 89 = 1
  /-- (E) bilinearity (`[Silverman, III.8.1 (a)]`) -/
  e_add_left : ∀ S₁ S₂ S', W.e (S₁ + S₂) S' = W.e S₁ S' * W.e S₂ S'
  /-- (E) bilinearity (`[Silverman, III.8.1 (a)]`) -/
  e_add_right : ∀ S S₁ S₂, W.e S (S₁ + S₂) = W.e S S₁ * W.e S S₂
  /-- (E) alternating (`[Silverman, III.8.1 (b)]`) -/
  e_alt : ∀ S, W.e S S = 1
  /-- (E) non-degenerate (`[Silverman, III.8.1 (c)]`, in the first variable by (b)) -/
  e_nondeg : ∀ S, (∀ S', W.e S S' = 1) → S = 0
  /-- (E) Galois transport of the Weil pairing, `e_{σE}(σS, σS') = σ(e_E(S, S'))` for `σ` not
  necessarily fixing the field of definition of `E` (this is the form used; `[Silverman, III.8.1 (d)]`
  states it for `σ` fixing that field, and the general form follows from the construction), and
  compatibility with the isomorphism `ψ` (`[Silverman, III.8.2]` for the isogeny `ψ` of degree `1`) -/
  e_gal : ∀ σ, Fix σ → ∀ S S', W.e (W.Psi σ S) (W.Psi σ S') = σ (W.e S S')

/-- The narrower inputs replacing `Y89GInputs.weilGal`: the data `WeilPt` at each `y`, valid at every
non-cuspidal quadratic `y` whose image `x` on `X₀(89)` is quadratic and maps to a rational point of
`X₀(89)/w₈₉`, for the `σ` fixing `K = ℚ(y)` (embedded by `DG.emb y`). -/
structure WeilInputs {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (DG : Y89GData Q2) : Type 1 where
  /-- the data at each `y` -/
  W : (Q2.XH 89).Cl → WeilPt
  /-- (E), (E/O), (M) the facts, see `WeilPt.Valid` -/
  valid : ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → (Q2.XH 89).deg y = 2 →
    (Q2.X0 89).deg ((Q2.rhoH 89).f y) = 2 → DG.D.X0plus.deg (DG.D.wq ((Q2.rhoH 89).f y)) = 1 →
      (W y).Valid (fun σ => ∀ k : DG.D.res y, σ (DG.emb y k) = DG.emb y k)

/-! ## The argument (genuine) -/

namespace WeilPt

variable {W : WeilPt} {Fix : (Qbar ≃ₐ[ℚ] Qbar) → Prop}

theorem Valid.e_zero_left (V : W.Valid Fix) (S' : W.E) : W.e 0 S' = 1 := by
  have h := V.e_add_left 0 0 S'
  rw [add_zero] at h
  have hne : W.e 0 S' ≠ 0 := by
    intro h0; have := V.e_mu 0 S'; rw [h0] at this; norm_num at this
  exact (mul_eq_left₀ hne).mp h.symm

theorem Valid.e_zero_right (V : W.Valid Fix) (S : W.E) : W.e S 0 = 1 := by
  have h := V.e_add_right S 0 0
  rw [add_zero] at h
  have hne : W.e S 0 ≠ 0 := by
    intro h0; have := V.e_mu S 0; rw [h0] at this; norm_num at this
  exact (mul_eq_left₀ hne).mp h.symm

theorem Valid.e_nsmul_left (V : W.Valid Fix) (n : ℕ) (S S' : W.E) :
    W.e (n • S) S' = W.e S S' ^ n := by
  induction n with
  | zero => rw [zero_smul, V.e_zero_left, pow_zero]
  | succ n ih => rw [succ_nsmul, V.e_add_left, ih, pow_succ]

theorem Valid.e_nsmul_right (V : W.Valid Fix) (n : ℕ) (S S' : W.E) :
    W.e S (n • S') = W.e S S' ^ n := by
  induction n with
  | zero => rw [zero_smul, V.e_zero_right, pow_zero]
  | succ n ih => rw [succ_nsmul, V.e_add_right, ih, pow_succ]

theorem zsmul_eq_val (c : ZMod 89) (S : W.E) : c • S = c.val • S := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul]

theorem Valid.e_smul_left (V : W.Valid Fix) (c : ZMod 89) (S S' : W.E) :
    W.e (c • S) S' = W.e S S' ^ c.val := by
  rw [zsmul_eq_val, V.e_nsmul_left]

theorem Valid.e_smul_right (V : W.Valid Fix) (c : ZMod 89) (S S' : W.E) :
    W.e S (c • S') = W.e S S' ^ c.val := by
  rw [zsmul_eq_val, V.e_nsmul_right]

/-- `E[89] = ⟨P, T⟩`. -/
theorem Valid.span (V : W.Valid Fix) (S : W.E) : ∃ a b : ZMod 89, S = a • W.P + b • W.T := by
  have := V.fin_E
  have hli : LinearIndependent (ZMod 89) ![W.P, W.T] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg W.phi hst
    rw [map_add, map_smul, map_smul, V.phiP, V.phiT, smul_zero, zero_add, map_zero] at h1
    have ht : t = 0 := (smul_eq_zero.mp h1).resolve_right V.Q_ne
    subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right V.P_ne, rfl⟩
  have htop : Submodule.span (ZMod 89) (Set.range ![W.P, W.T]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, V.finrank_E])
  have hS : S ∈ Submodule.span (ZMod 89) (Set.range ![W.P, W.T]) := htop ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_singleton, Set.pair_comm, Submodule.mem_span_pair] at hS
  obtain ⟨a, b, h⟩ := hS
  exact ⟨a, b, h.symm⟩

theorem pow_val_mul {ζ : Qbar} (h89 : ζ ^ 89 = 1) (a b : ZMod 89) :
    ζ ^ (a * b).val = ζ ^ (a.val * b.val) := by
  rw [ZMod.val_mul]
  conv_rhs => rw [← Nat.mod_add_div (a.val * b.val) 89, pow_add, pow_mul, h89, one_pow, mul_one]

/-- `ζ = e(P, T)` is a primitive `89`-th root of unity. -/
theorem Valid.prim (V : W.Valid Fix) : IsPrimitiveRoot (W.e W.P W.T) 89 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_prime (V.e_mu _ _) fun h1 => V.P_ne (V.e_nondeg _ fun S' => ?_)
  obtain ⟨a, b, rfl⟩ := V.span S'
  rw [V.e_add_right, V.e_smul_right, V.e_smul_right, V.e_alt, h1, one_pow, one_pow, one_mul]

/-- The Galois step: `σ(ζ) = ζ^u` with `u ∈ U`, for `σ` fixing `K`. -/
theorem Valid.gal (V : W.Valid Fix) (σ : Qbar ≃ₐ[ℚ] Qbar) (hσ : Fix σ) :
    ∃ u ∈ U89, σ (W.e W.P W.T) = W.e W.P W.T ^ (u : ZMod 89).val := by
  obtain ⟨a, ha, hPa⟩ := V.psiP σ hσ
  obtain ⟨b', hb', hQb⟩ := V.psiQ σ hσ
  obtain ⟨α, hα, hαlin, hχ⟩ := V.chi_aut σ hσ
  obtain ⟨c, b, hT⟩ := V.span (W.Psi σ W.T)
  -- `φ(Ψ T) = b Q`, and `φ(Ψ T) = χ(Q) = α(Ψ' Q) = b' α(Q)`
  have h1 : W.phi (W.Psi σ W.T) = b • W.Q := by
    rw [hT, map_add, map_smul, map_smul, V.phiP, V.phiT, smul_zero, zero_add]
  have h2 : W.phi (W.Psi σ W.T) = (b' : ZMod 89) • α W.Q := by
    rw [← V.chi_phi σ hσ, V.phiT, hχ, hQb, hαlin]
  have hαQ : α W.Q = ((b'⁻¹ : (ZMod 89)ˣ) * b : ZMod 89) • W.Q := by
    rw [mul_smul, ← h1, h2, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  -- `lem:CM`: `b = ± b'`, so `b = u' ∈ U`
  have hu' : ∃ u' ∈ U89, (u' : ZMod 89) = b := by
    rcases V.cm_fix α hα _ hαQ with h | h
    · refine ⟨b', hb', ?_⟩
      have := congrArg (fun z => (b' : ZMod 89) * z) h
      simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        mul_one] at this
      exact this.symm
    · have hneg : -b' ∈ U89 := by
        have := U89.mul_mem neg_one_mem_U89 hb'
        rwa [neg_one_mul] at this
      refine ⟨-b', hneg, ?_⟩
      have := congrArg (fun z => (b' : ZMod 89) * z) h
      simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        mul_neg, mul_one] at this
      rw [Units.val_neg, this]
  obtain ⟨u', hu'U, hu'b⟩ := hu'
  refine ⟨a * u', U89.mul_mem ha hu'U, ?_⟩
  have h89 := V.e_mu W.P W.T
  rw [← V.e_gal σ hσ, hPa, hT, Units.val_mul, hu'b, pow_val_mul h89, V.e_smul_left, V.e_add_right,
    V.e_smul_right, V.e_smul_right, V.e_alt, one_pow, one_mul, ← pow_mul, mul_comm b.val]

end WeilPt

/-- **The field `Y89GInputs.weilGal`** (`Stage3/Lemmas/Y89Gal.lean`), exactly its type, from
`WeilInputs DG`. -/
theorem weilGal_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} {DG : Y89GData Q2}
    (I : WeilInputs DG) :
    ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → (Q2.XH 89).deg y = 2 →
      (Q2.X0 89).deg ((Q2.rhoH 89).f y) = 2 → DG.D.X0plus.deg (DG.D.wq ((Q2.rhoH 89).f y)) = 1 →
        ∃ ζ : Qbar, IsPrimitiveRoot ζ 89 ∧ ∀ σ : Qbar ≃ₐ[ℚ] Qbar,
          (∀ k : DG.D.res y, σ (DG.emb y k) = DG.emb y k) → ∃ u ∈ U89, σ ζ = ζ ^ (u : ZMod 89).val := by
  intro y hnc hy hx hw
  have V := I.valid y hnc hy hx hw
  exact ⟨_, V.prim, fun σ hσ => V.gal σ hσ⟩

/-- `Y89GInputs` with the (O) field `weilGal` replaced by `weil : WeilInputs DG`. -/
structure Y89GInputsB {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the data -/
  DG : Y89GData Q2
  /-- (M) as `Y89GInputs.res_fd` -/
  res_fd : ∀ y, FiniteDimensional ℚ (DG.D.res y)
  /-- (M) as `Y89GInputs.res_deg` -/
  res_deg : ∀ y, Module.finrank ℚ (DG.D.res y) = (Q2.XH 89).deg y
  /-- (E) as `Y89GInputs.mazur89` -/
  mazur89 : ¬ (Q2.X0 89).HasNoncuspRational
  /-- (E) as `Y89GInputs.nv` -/
  nv : ∀ x : (Q2.X0 89).Cl, ¬ (Q2.X0 89).IsCusp x → (Q2.X0 89).deg x = 2 →
    DG.D.X0plus.deg (DG.D.wq x) = 1
  /-- (E), (E/O), (M) the narrower inputs of the Weil-pairing step -/
  weil : WeilInputs DG

/-- `Y89GInputs` from `Y89GInputsB` (the field `weilGal` by `weilGal_of`). -/
def Y89GInputsB.toY89GInputs {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : Y89GInputsB Q2) :
    Y89GInputs Q2 :=
  ⟨I.DG, I.res_fd, I.res_deg, I.mazur89, I.nv, weilGal_of I.weil⟩

end Paper57.Stage3.Narrow.WeilY89
