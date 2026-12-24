import Paper57.Stage3.Nonstrange.Inputs

/-!
# Paper 57, Stage 3, track H: `NonstrangeInputs.reduction` from narrower inputs

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, proof of `lem:nonstrange` (line 145):

> The space `V` and the action of `T₂` are the reductions of their analogues over the ring of integers of
> `ℚ(χ)` localized at a prime above `q`. […]

Track E's field `NonstrangeInputs.reduction` ((M)+(O), review E should-fix 2) asserts, for each pair and each
even `χ` of order `n`, the conclusion `IntegralModel (run p n) (M p χ)`: a `k × k` matrix `A` and a vector `v`
over a ring `R` whose reductions are the computation's operator and vector on the cuspidal subspace over `𝔽_q`
and whose base changes are `T₂` and `α{0, ∞}` on `𝕊₂(p, χ)⁺` over `ℂ`. It contains (i) the base change of the
Manin presentation, (ii) freeness of the lattice of Manin symbols, (iii) the reduction of the cuspidal lattice,
(iv) that Magma's space over `GF(q)` is the reduction. Here (iii) is **proved**, and (i), (ii), (iv) are
separated into named inputs on the *ambient* lattice (where the computation and the presentation live):

* `IntData W D`: a local ring `R` (`ℤ[ζ_n]` localized at a prime above `q`) with residue map `ρ : R → 𝔽_q`
  and embedding `ι : R → ℂ`; in an `R`-basis of the `+1`-quotient `M_R` of the Manin symbols of weight `2`,
  level `p`, character `χ_R` (rank `N = W.N`) lifting the basis of the computation: the matrices `Tm` (`T₂`),
  `αm` (`α`), `Bd` (the boundary map to the boundary symbols, free of rank `2`), `Tb` (`T₂` on the boundary
  symbols), the vector `s` (`{0, ∞}`); over `ℂ` the map `Φ : M_R ⊗_ι ℂ → V` and `T`, `α` in the Hecke algebra.
* `IntLink I` (Prop): (M) `ρ` surjective, `ι` injective; (M, what Magma computes) `W.T = Tm mod ρ`,
  `W.e = αm s mod ρ`, the boundary map over `𝔽_q` has rank `2`; (E/M) `Bd Tm = Tb Bd` (the Hecke operators
  commute with the boundary map), `Bd (αm s) = 0` (`e' = α{0,∞}` is cuspidal: `α` kills the boundary symbols,
  on which `T₂` has the Eisenstein eigenvalues `1 + 2χ(2)`, `2 + χ(2)`); (E) base change of the Manin
  presentation to `ℂ` (`Φ` intertwines `Tm`, `αm` with `T`, `α`, maps `s` to `{0, ∞}` and the kernel of the
  boundary map onto `𝕊₂(p, χ)⁺`). Freeness (ii) is in the data (`M_R ≃ R^N`); it is equivalent to
  `N = dim_ℂ 𝕄₂(p, χ)⁺ = dim S₂(p, χ) + 2`, i.e. (with the record's `N = k + 2`) to `k = dim S₂(p, χ)`, which
  review E checked for all `10991` pairs (Cohen–Oesterlé).
* Proved: `surj_of_map` (Nakayama: the boundary map is surjective over `R`), `ker_basis` (its kernel, the
  cuspidal lattice, is a direct summand, free of rank `N - 2 = k` over the local ring `R`:
  `Module.free_of_flat_of_isLocalRing`), `integralModel_of` (the cuspidal lattice with `T₂` and `e'` on it gives
  exactly `IntegralModel W D`), `NonstrangeInputsH.toInputs : NonstrangeInputs IsStrange` (exactly the type of
  the former field `LargeInputs4.nonstrangeIn` (now `nonstrangeH`, to which `Final.lean` applies `toInputs`); `reduction` from `intData`, `intLink` and the
  record's `N = k + 2`, the other fields copied).

Pinpoints of the (E) facts: see the field docstrings (UNVERIFIED where marked).
-/

namespace Paper57.Stage3.Final2.NonstrangeH

open Module Matrix IsLocalRing Paper57 Paper57.Large Paper57.Stage2.Global Paper57.Stage3.Nonstrange

/-! ## Commutative algebra over a local ring (genuine) -/

/-- Nakayama: over a local ring `R` with a surjection `ρ` onto a field, a matrix whose reduction is
surjective is surjective. -/
theorem surj_of_map {R K : Type} [CommRing R] [IsLocalRing R] [Field K] (ρ : R →+* K)
    (hρ : Function.Surjective ρ) {m n : ℕ} (B : Matrix (Fin m) (Fin n) R)
    (h : Function.Surjective (B.map ρ).mulVecLin) : Function.Surjective B.mulVecLin := by
  classical
  have hker : ∀ z : R, ρ z = 0 → z ∈ maximalIdeal R := by
    intro z hz
    by_contra hm
    have hu : IsUnit z := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hm
    have := hu.map ρ
    rw [hz] at this
    exact not_isUnit_zero this
  have htop : (⊤ : Submodule R (Fin m → R)) ≤ LinearMap.range B.mulVecLin := by
    apply Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R) Module.Finite.fg_top
    · rw [← Ideal.jacobson_bot]; exact maximalIdeal_le_jacobson _
    · intro w _
      obtain ⟨xb, hxb⟩ := h (fun i => ρ (w i))
      choose lift hlift using hρ
      let x : Fin n → R := fun j => lift (xb j)
      have hd : ∀ i, w i - (B *ᵥ x) i ∈ maximalIdeal R := by
        intro i
        apply hker
        have := congrFun hxb i
        simp only [Matrix.mulVecLin_apply] at this
        rw [map_sub]
        have h2 : ρ ((B *ᵥ x) i) = ((B.map ρ) *ᵥ xb) i := by
          rw [RingHom.map_mulVec]
          congr 1
          funext j; simp [x, hlift]
        rw [h2, this, sub_self]
      have hw : w = B *ᵥ x + ∑ i, (w i - (B *ᵥ x) i) • Pi.single i 1 := by
        funext i'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hw]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) ?_
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hd i) Submodule.mem_top
  intro w
  exact htop Submodule.mem_top

/-- The kernel of a surjective `B : R^N → R²` over a local ring (`N = k + 2`) is free of rank `k`, with a
splitting: `B J = 0`, `B σ = 1`, `J π = 1 - σ B` (`J` a basis of the kernel). -/
theorem ker_basis {R : Type} [CommRing R] [IsLocalRing R] {N k : ℕ} (hN : N = k + 2)
    (B : Matrix (Fin 2) (Fin N) R) (hB : Function.Surjective B.mulVecLin) :
    ∃ (J : Matrix (Fin N) (Fin k) R) (π : Matrix (Fin k) (Fin N) R) (σ : Matrix (Fin N) (Fin 2) R),
      B * J = 0 ∧ B * σ = 1 ∧ J * π = 1 - σ * B := by
  classical
  choose y hy using fun i : Fin 2 => hB (Pi.single i 1)
  let σ : Matrix (Fin N) (Fin 2) R := Matrix.of fun r i => y i r
  have hBσ : B * σ = 1 := by
    ext i j
    have := congrFun (hy j) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, σ, Matrix.of_apply, this, Matrix.one_apply, Pi.single_apply]
  let K := LinearMap.ker B.mulVecLin
  let P : Matrix (Fin N) (Fin N) R := 1 - σ * B
  have hBP : B * P = 0 := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBσ, Matrix.one_mul, sub_self]
  have hPσ : P * σ = 0 := by
    simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hBσ, Matrix.mul_one, sub_self]
  have hPK : ∀ x, P *ᵥ x ∈ K := by
    intro x
    show B.mulVecLin (P *ᵥ x) = 0
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hBP, Matrix.zero_mulVec]
  let projK : (Fin N → R) →ₗ[R] K := LinearMap.codRestrict K P.mulVecLin hPK
  have hPid : ∀ x ∈ K, P *ᵥ x = x := by
    intro x hx
    have hx' : B *ᵥ x = 0 := hx
    simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx',
      Matrix.mulVec_zero, sub_zero]
  have hsplit : projK.comp K.subtype = LinearMap.id := by
    ext ⟨x, hx⟩ : 1
    exact Subtype.ext (hPid x hx)
  have : Module.Projective R K := Module.Projective.of_split K.subtype projK hsplit
  have : Module.Finite R K := Module.Finite.of_surjective projK (fun z =>
    ⟨(z : Fin N → R), by simpa using LinearMap.congr_fun hsplit z⟩)
  have : Module.Free R K := Module.free_of_flat_of_isLocalRing
  -- `R^N ≃ K × R²`
  let e : (Fin N → R) ≃ₗ[R] K × (Fin 2 → R) := LinearEquiv.ofLinearMap
    (projK.prod B.mulVecLin) (K.subtype.coprod σ.mulVecLin)
    (by
      apply LinearMap.prod_ext
      · refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.id_apply,
          LinearMap.coprod_apply, LinearMap.prod_apply, map_zero, add_zero, Submodule.subtype_apply]
        exact Prod.ext (Subtype.ext (hPid x x.2)) x.2
      · refine LinearMap.ext fun z => ?_
        simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.id_apply,
          LinearMap.coprod_apply, LinearMap.prod_apply, map_zero, zero_add]
        refine Prod.ext (Subtype.ext ?_) ?_
        · show P *ᵥ (σ *ᵥ z) = 0
          rw [Matrix.mulVec_mulVec, hPσ, Matrix.zero_mulVec]
        · show B *ᵥ (σ *ᵥ z) = z
          rw [Matrix.mulVec_mulVec, hBσ, Matrix.one_mulVec])
    (by
      refine LinearMap.ext fun x => ?_
      show P *ᵥ x + σ *ᵥ (B *ᵥ x) = x
      simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      abel)
  have hk : Module.finrank R K = k := by
    have := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    omega
  let b := Module.finBasisOfFinrankEq R K hk
  let Jl : (Fin k → R) →ₗ[R] (Fin N → R) := K.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let πl : (Fin N → R) →ₗ[R] (Fin k → R) := b.equivFun.toLinearMap ∘ₗ projK
  refine ⟨LinearMap.toMatrix' Jl, LinearMap.toMatrix' πl, σ, ?_, hBσ, ?_⟩
  · have : B.mulVecLin ∘ₗ Jl = 0 := by
      refine LinearMap.ext fun x => ?_
      exact (b.equivFun.symm x).2
    have hB' : LinearMap.toMatrix' B.mulVecLin = B := LinearMap.toMatrix'_toLin' B
    rw [← hB', ← LinearMap.toMatrix'_comp, this, map_zero]
  · have : Jl ∘ₗ πl = P.mulVecLin := by
      refine LinearMap.ext fun x => ?_
      show ((b.equivFun.symm (b.equivFun (projK x)) : K) : Fin N → R) = P *ᵥ x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [← LinearMap.toMatrix'_comp, this]
    exact LinearMap.toMatrix'_toLin' P

/-! ## The integral model on the ambient lattice -/

/-- Data: the ambient integral model for the computation `W` and the complex space `D` (see the module
docstring). -/
structure IntData (W : FqRun) {p : ℕ} {χ : DirichletCharacter ℂ p} (D : MSPlus p χ) : Type 1 where
  /-- `R = ℤ[ζ_n]` localized at a prime above `q` (`n ∣ q - 1`, so the residue field is `𝔽_q`) -/
  R : Type
  [ring : CommRing R]
  [loc : IsLocalRing R]
  /-- the residue map, `ρ ∘ χ_R = χ_q` -/
  ρ : R →+* ZMod W.q
  /-- the embedding with `ι ∘ χ_R = χ` -/
  ι : R →+* ℂ
  /-- `T₂` on `M_R` (column vectors, in the basis lifting the computation's basis) -/
  Tm : Matrix (Fin W.N) (Fin W.N) R
  /-- the boundary map `M_R → B_R ≃ R²` (boundary symbols of the two cusps) -/
  Bd : Matrix (Fin 2) (Fin W.N) R
  /-- `T₂` on `B_R` -/
  Tb : Matrix (Fin 2) (Fin 2) R
  /-- `{0, ∞}` in `M_R` -/
  s : Fin W.N → R
  /-- `α = (T₂ - 1 - 2χ(2))(T₂ - 2 - χ(2))` (or its `T₃` analogue) on `M_R` -/
  αm : Matrix (Fin W.N) (Fin W.N) R
  /-- `M_R ⊗_ι ℂ → V` (the Manin presentation over `ℂ`) -/
  Φ : (Fin W.N → ℂ) →ₗ[ℂ] D.V
  /-- `T₂` on `V` -/
  T : Module.End ℂ D.V
  /-- `α` on `V` -/
  α : Module.End ℂ D.V

attribute [instance] IntData.ring IntData.loc

/-- The narrower inputs replacing `reduction` for one computation `W` and one `D`. Categories: (E) external
theorem, (M) model link (including what Magma's computation is). -/
structure IntLink {W : FqRun} {p : ℕ} {χ : DirichletCharacter ℂ p} {D : MSPlus p χ} (I : IntData W D) :
    Prop where
  /-- (M) `ρ` is the residue map of `R` onto `𝔽_q` (surjective: `q` splits in `ℚ(ζ_n)` as `n ∣ q - 1`) -/
  rho_surj : Function.Surjective I.ρ
  /-- (M) `ι` is an embedding -/
  iota_inj : Function.Injective I.ι
  /-- (M)+(F) (what Magma computes; with (ii), see the module docstring) Magma's `ModularSymbols(χ_q, 2, +1)` over
  `GF(q)` is `M_R ⊗_ρ 𝔽_q` (the same Manin presentation with the relations reduced; `q ∤ 6`), and its `T₂`
  (Heilbronn-type matrices, `[Me94, §2.3, proof of Theorem 2]`, as implemented in Magma) is the reduction of
  `Tm` -/
  magma_T : W.T = I.Tm.map I.ρ
  /-- (M, what Magma computes) the computation's `e'` is the reduction of `α{0, ∞}` -/
  magma_e : W.e = I.ρ ∘ (I.αm *ᵥ I.s)
  /-- (M)+(F) (what Magma computes, with the record's `N = k + 2`; the freeness of the lattice, equivalent to `k = dim S₂(p, χ)`, was checked for all 10991 pairs by review E, `review/stage3-scratch-E/`) the boundary map over `𝔽_q` has rank `2` (the
  cuspidal subspace of Magma's space has dimension `k = N - 2`) -/
  bd_rank : Function.Surjective (I.Bd.map I.ρ).mulVecLin
  /-- (E/M) (`[Me94, §2.1, Proposition 11]` and its proof: `∂ ∘ T_Δ = T̃_Δ ∘ ∂`, Stage 3 review of track H) the Hecke operators commute with the boundary map (`T₂` acts on the boundary symbols by `Tb`; the
  boundary map `[Me94, §1.4, Propositions 5, 6]` is that of homology, with which the Hecke correspondences
  commute; checked in the local copy that §1.4 defines the boundary map and gives its formula on Manin
  symbols; a pinpoint for the commutation is UNVERIFIED) -/
  bd_T : I.Bd * I.Tm = I.Tb * I.Bd
  /-- (E/M) `e' = α{0, ∞}` is cuspidal: `α` kills the boundary symbols, on which `T₂` has the eigenvalues
  `1 + 2χ(2)`, `2 + χ(2)` of the Eisenstein series of weight `2` and character `χ` (`[DS05, Theorem 4.6.2]`:
  for `χ` primitive modulo the prime `p` the basis of `E₂(p, χ)` is `E₂^{1,χ}`, `E₂^{χ,1}`; `[DS05,
  Proposition 5.2.3]`: `T₂ E₂^{ψ,φ} = (ψ(2) + 2φ(2)) E₂^{ψ,φ}`; both checked in the local copy; the
  identification of the boundary symbols with the Eisenstein part as Hecke modules is (M)); over `R` as `ι` is
  injective. Also checked by Magma for 5 pairs in review E (Recomputations 3) -/
  e_cusp : I.Bd *ᵥ (I.αm *ᵥ I.s) = 0
  /-- (E/M) `T` (the `T₂` of `V`) is in the Hecke algebra -/
  hT : I.T ∈ D.heckeAlg
  /-- (E/M) `α` is in the Hecke algebra -/
  hα : I.α ∈ D.heckeAlg
  /-- (E) base change of the Manin presentation: over `ℂ`, `𝕄₂(Γ) ≅ M/(M^σ + M^τ)` with `M = ℂ[Γ\SL₂(ℤ)]`
  (`[Me94, §1.7, Proposition 9]` and its proof, with `§1.2, Proposition 1`; `Γ₁(p)`: §2.2; character: §2.5,
  the quotient identifying `[P, (λu, λv)]` with `χ(λ)[P, (u, v)]`; the star involution: §1.6, Proposition 7,
  §2.2, Proposition 12; Hecke operators on Manin symbols: §2.3, Theorem 2), all checked in the local copy
  `Merel - Universal Fourier expansions of modular forms.pdf`; the same presentation over `R`
  base-changes along `ι` (cokernels commute with `⊗`): `Φ` intertwines `T₂` -/
  Φ_T : ∀ x, I.T (I.Φ x) = I.Φ (I.Tm.map I.ι *ᵥ x)
  /-- (E) the same for `α` -/
  Φ_α : ∀ x, I.α (I.Φ x) = I.Φ (I.αm.map I.ι *ᵥ x)
  /-- (E) `Φ` maps the Manin symbol of `{0, ∞}` to `{0, ∞}` -/
  Φ_s : I.Φ (I.ι ∘ I.s) = D.sym
  /-- (E) `Φ` maps the kernel of the boundary map over `ℂ` onto the cuspidal subspace `𝕊₂(p, χ)⁺` (the
  kernel of the boundary map of `V`) -/
  Φ_cusp : (LinearMap.ker (I.Bd.map I.ι).mulVecLin).map I.Φ = D.cusp

/-- **The integral model on the cuspidal lattice** (`IntegralModel`, the conclusion of track E's
`reduction`), from the ambient model and the record's `q` prime, `N = k + 2`: the cuspidal lattice `ker Bd` is free of
rank `k` with basis `J` (`ker_basis`, the boundary map being surjective by `surj_of_map`), `T₂` preserves it
(`Bd Tm = Tb Bd`), `A = π Tm J`, `v = π (αm s)` (`e'` is cuspidal), `jq = J mod ρ`, `jC = Φ ∘ J^ι`. -/
theorem integralModel_of {W : FqRun} {p : ℕ} {χ : DirichletCharacter ℂ p} {D : MSPlus p χ}
    (hq : W.q.Prime) (hNk : W.N = W.k + 2) (I : IntData W D) (h : IntLink I) : IntegralModel W D := by
  have : Fact W.q.Prime := ⟨hq⟩
  obtain ⟨J, π, σ, hBJ, hBσ, hJπ⟩ := ker_basis hNk I.Bd (surj_of_map I.ρ h.rho_surj I.Bd h.bd_rank)
  set A : Matrix (Fin W.k) (Fin W.k) I.R := π * I.Tm * J with hA
  set v : Fin W.k → I.R := π *ᵥ (I.αm *ᵥ I.s) with hv
  -- `Tm J = J A` and `J v = αm s`
  have hTJ : I.Tm * J = J * A := by
    have hP : J * A = (1 - σ * I.Bd) * (I.Tm * J) := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJπ, Matrix.mul_assoc]
    rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I.Bd, h.bd_T,
      Matrix.mul_assoc, hBJ, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have hJv : J *ᵥ v = I.αm *ᵥ I.s := by
    rw [hv, Matrix.mulVec_mulVec, hJπ, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      h.e_cusp, Matrix.mulVec_zero, sub_zero]
  refine ⟨I.R, inferInstance, I.ρ, I.ι, h.iota_inj, A, v, (J.map I.ρ).mulVecLin,
    I.Φ ∘ₗ (J.map I.ι).mulVecLin, I.T, I.α, h.hT, h.hα, ?_, ?_, ?_, ?_, ?_⟩
  · -- `W.T` on `jq x`
    intro x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h.magma_T, ← Matrix.map_mul, hTJ]
  · -- `W.e = jq (ρ ∘ v)`
    rw [h.magma_e, ← hJv]
    funext i
    simp only [Matrix.mulVecLin_apply, Function.comp_apply, RingHom.map_mulVec]
  · -- `range jC = cusp`
    rw [LinearMap.range_comp, ← h.Φ_cusp]
    congr 1
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      show (I.Bd.map I.ι) *ᵥ ((J.map I.ι) *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBJ, Matrix.map_zero _ (map_zero I.ι),
        Matrix.zero_mulVec]
    · intro x hx
      have hx' : (I.Bd.map I.ι) *ᵥ x = 0 := hx
      refine ⟨(π.map I.ι) *ᵥ x, ?_⟩
      show (J.map I.ι) *ᵥ ((π.map I.ι) *ᵥ x) = x
      have hJπι : J.map I.ι * π.map I.ι = 1 - σ.map I.ι * I.Bd.map I.ι := by
        rw [← Matrix.map_mul, hJπ, Matrix.map_sub _ (map_sub I.ι), Matrix.map_one _ (map_zero I.ι) (map_one I.ι),
          Matrix.map_mul]
      rw [Matrix.mulVec_mulVec, hJπι, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        hx', Matrix.mulVec_zero, sub_zero]
  · -- `T (jC x) = jC (A x)`
    intro x
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, h.Φ_T, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, hTJ]
  · -- `jC (ι ∘ v) = α {0, ∞}`
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    have : (J.map I.ι) *ᵥ (I.ι ∘ v) = (I.αm.map I.ι) *ᵥ (I.ι ∘ I.s) := by
      funext i
      rw [← RingHom.map_mulVec, hJv, RingHom.map_mulVec]
    rw [this, ← h.Φ_α, h.Φ_s]

/-! ## The bundle -/

/-- Track E's `NonstrangeInputs` with `reduction` replaced by the ambient integral models `intData` and their
narrower inputs `intLink`; the other fields copied verbatim (types), with the docstrings of
`Nonstrange/Inputs.lean` shortened (the pinpoints there were checked by track E and review E, not again by
track H). -/
structure NonstrangeInputsH (IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop) : Type 1 where
  /-- Abstract data: the spaces of modular symbols over `ℂ` (as `NonstrangeInputs.M`). -/
  M : (p : ℕ) → (χ : DirichletCharacter ℂ p) → MSPlus p χ
  /-- (M, definition) as `NonstrangeInputs.strange_def` (`[DSt, Definition 5.1 (1), (2)]`). -/
  strange_def : ∀ r ∈ largeRows, ∀ χ : DirichletCharacter ℂ r.p, IsStrange r.p χ →
    χ.Even ∧ ∃ f, (M r.p χ).LZero f
  /-- (E/M) as `NonstrangeInputs.proj_hecke` (`[Me94, §2.3]`). -/
  proj_hecke : ∀ r ∈ largeRows, ∀ χ : DirichletCharacter ℂ r.p, χ.Even →
    ∀ f l, l.Prime → Commute ((M r.p χ).proj f) ((M r.p χ).hecke l)
  /-- (E) as `NonstrangeInputs.proj_cusp` (`[Me94, §2.5, Proposition 14]`). -/
  proj_cusp : ∀ r ∈ largeRows, ∀ χ : DirichletCharacter ℂ r.p, χ.Even →
    ∀ f, ∃ v ∈ (M r.p χ).cusp, (M r.p χ).proj f v ≠ 0
  /-- (E) as `NonstrangeInputs.manin` (`[Me94, §2.1, Proposition 10]`, `[DS05, Proposition 5.10.1,
  Theorem 5.10.2]`). -/
  manin : ∀ r ∈ largeRows, ∀ χ : DirichletCharacter ℂ r.p, χ.Even →
    ∀ f, (M r.p χ).LZero f → (M r.p χ).proj f (M r.p χ).sym = 0
  /-- Abstract data: the computation over `𝔽_q` for the pair `(p, n)` (as `NonstrangeInputs.run`). -/
  run : ℕ → ℕ → FqRun
  /-- (F) as `NonstrangeInputs.record` (`scripts/stage3/E/check_records.py`,
  `logs/stage3/E/check_records.log`). -/
  record : ∀ r ∈ largeRows, ∀ n ∈ r.cert, (run r.p n).Record r.p n
  /-- Abstract data: the ambient integral model for the pair `(p, n)` and the character `χ` (see `IntData`). -/
  intData : (p n : ℕ) → (χ : DirichletCharacter ℂ p) → IntData (run p n) (M p χ)
  /-- (M), (E) the narrower inputs of the ambient integral models (see `IntLink`), for every even character
  `χ` of order `n` (the Galois conjugacy of these characters is not a separate input, as in `reduction`).
  Replaces, with the proved `integralModel_of`, track E's field `NonstrangeInputs.reduction` (category M+O). -/
  intLink : ∀ r ∈ largeRows, ∀ n ∈ r.cert, ∀ χ : DirichletCharacter ℂ r.p, χ.Even →
    orderOf χ = n → IntLink (intData r.p n χ)

/-- **Track E's `NonstrangeInputs`** (exactly the type of the former field `LargeInputs4.nonstrangeIn` (now `nonstrangeH`) of
`Final.lean`) from `NonstrangeInputsH`: `reduction` by `integralModel_of` (with `N = k + 2` from the
record). -/
def NonstrangeInputsH.toInputs {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (I : NonstrangeInputsH IsStrange) : NonstrangeInputs IsStrange where
  M := I.M
  strange_def := I.strange_def
  proj_hecke := I.proj_hecke
  proj_cusp := I.proj_cusp
  manin := I.manin
  run := I.run
  record := I.record
  reduction := fun r hr n hn χ hev hχ =>
    integralModel_of (I.record r hr n hn).1 (I.record r hr n hn).2.2.2.1 (I.intData r.p n χ)
      (I.intLink r hr n hn χ hev hχ)

end Paper57.Stage3.Final2.NonstrangeH
