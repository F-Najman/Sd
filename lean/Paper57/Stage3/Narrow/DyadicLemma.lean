import Mathlib
import Paper57.Stage3.Lemmas.Dyadic

/-!
# Paper 57, Stage 3, track D: `lem:dyadic` from narrower inputs

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, `lem:dyadic` and its proof:

> Let `S = H⁰(X₀(p)_{ℤ₂}, Ω¹)`, `M = S[I]`, and `L = π^*H⁰(A_{ℤ₂}, Ω¹) ⊆ M`. We first show that
> `2M ⊆ L`. This follows from a theorem of Raynaud [AU, Appendix A, Theorem A.1] […] (compare
> [ARS, Section 4.4]). […] The pairing `𝕋 ⊗ ℤ₂ × S → ℤ₂`, `(t, ω) ↦ a₁(tω)`, is perfect (see
> [AU, Lemma 2.1]), so `M ≃ Hom(𝕋/I ⊗ ℤ₂, ℤ₂)`. As `𝕋e ≃ 𝕋/I`, our assumption implies that the map
> `M → ℤ₂^m`, `ω ↦ (a₁(ω), …, a_m(ω))`, is surjective […]. The cotangent map of `f_m` at `m∞` is
> `ω ↦ (a₁(π^*ω), −a₂(π^*ω), …, (−1)^{m−1} a_m(π^*ω))` [parentformal, Lemma 4.16], so by the two
> previous paragraphs its image contains `2ℤ₂^m`. Hence there are `g_1, …, g_m` as required.

This module proves the field `DyadicRest.dyadic_lemma` (`Stage3/Lemmas/Dyadic.lean`, category (O))
from `DyadicLemInputs W D C` (theorem `dyadic_lemma_of`, exactly the field type).

Proved here (no inputs): the linear algebra over `ℤ₂ = PadicInt 2` (`surj_of_indep`): if the rows
`T₁, …, T_m ∈ ℤ₂^r` are linearly independent modulo `2` (`Σ cₙTₙ ∈ 2ℤ₂^r ⇒ all cₙ ∈ 2ℤ₂`), then
`ℤ₂^r → ℤ₂^m`, `x ↦ (⟨Tₙ, x⟩)ₙ` is surjective (reduction to `𝔽₂ = ZMod 2`, rank of the reduced
matrix, Nakayama's lemma over the local ring `ℤ₂`); with the perfect pairing this is the surjectivity
of `M → ℤ₂^m`; with Raynaud's `2M ⊆ L` and Parent's formula, there is `ω ∈ L` whose cotangent image is
`2eᵢ` (`exists_cot`), which is the content of `lem:dyadic`.

Inputs ((E) external theorem with pinpoint, (M) model link): Raynaud's theorem (E), the perfect
pairing (E, surjectivity only) and `a_n(ω) = a₁(T_n ω)` (E), Parent's cotangent formula (E), the
meaning of `W p m` in coordinates of `𝕋/I ⊗ ℤ₂` (M), how the data `g_i` of `DyadicData` are chosen
from a cotangent vector `ωᵢ ∈ L` (M), `g_i(0) = 0` (M), the Taylor expansion of `f_m^* g_i` in the
coordinates `s_j` (M), and `Q_i = Σ s_j s_k h_{ijk}` with `h_{ijk} ∈ ℤ₂[[s]]` (M). The ultrametric
estimate `‖Q_i(s)‖ ≤ (max_j ‖s_j‖)²` of the field is proved (`IsUltrametricDist` for `ℤ₂`).
-/

namespace Paper57.Stage3.Narrow.DyadicLemma

open Paper57 Paper57.Stage3.Lemmas.Dyadic

/-! ## Linear algebra over `ℤ₂` (genuine) -/

/-- If `T₁, …, T_m ∈ ℤ₂^r` (the rows `A n`) are linearly independent modulo `2`, i.e. `Σ cₙ Tₙ ∈ 2ℤ₂^r`
implies `cₙ ∈ 2ℤ₂` for all `n`, then `x ↦ (Σ_k A n k * x k)ₙ`, `ℤ₂^r → ℤ₂^m`, is surjective. -/
theorem surj_of_indep {m r : ℕ} (A : Fin m → Fin r → ℤ_[2])
    (h : ∀ c : Fin m → ℤ_[2], (∀ k, ∃ y, ∑ n, c n * A n k = 2 * y) → ∀ n, ∃ y, c n = 2 * y) :
    ∀ v : Fin m → ℤ_[2], ∃ x : Fin r → ℤ_[2], ∀ n, ∑ k, A n k * x k = v n := by
  classical
  let φ : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod
  have hker : ∀ z : ℤ_[2], φ z = 0 → ∃ y, z = 2 * y := by
    intro z hz
    have : z ∈ RingHom.ker φ := hz
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by rw [← hy]; push_cast; ring⟩
  have hlift : ∀ g : ZMod 2, φ ((g.val : ℕ) : ℤ_[2]) = g := by
    intro g; rw [map_natCast, ZMod.natCast_zmod_val]
  have h2 : φ 2 = 0 := by rw [map_ofNat]; decide
  let Ab : Matrix (Fin m) (Fin r) (ZMod 2) := Matrix.of fun n k => φ (A n k)
  -- the rows of the reduction `Ab` are linearly independent over `𝔽₂`
  have hli : LinearIndependent (ZMod 2) Ab.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg n
    have hc := h (fun n => ((g n).val : ℤ_[2])) (fun k => by
      apply hker
      have := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [map_sum]
      simp only [map_mul, hlift]
      simpa [Ab, Matrix.row] using this) n
    obtain ⟨y, hy⟩ := hc
    have := congrArg φ hy
    rw [hlift, map_mul, h2, zero_mul] at this
    exact this
  -- so `Ab` has rank `m` and is surjective
  have hsurjb : Function.Surjective Ab.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, hli.rank_matrix, Module.finrank_fin_fun, Fintype.card_fin]
  -- Nakayama's lemma over the local ring `ℤ₂`
  let Aq : Matrix (Fin m) (Fin r) ℤ_[2] := Matrix.of A
  have htop : (⊤ : Submodule ℤ_[2] (Fin m → ℤ_[2])) ≤ LinearMap.range Aq.mulVecLin := by
    apply Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal ℤ_[2])
      Module.Finite.fg_top
    · rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson _
    · intro v _
      obtain ⟨xb, hxb⟩ := hsurjb (fun n => φ (v n))
      let x : Fin r → ℤ_[2] := fun k => ((xb k).val : ℤ_[2])
      have hw : ∀ n, ∃ y, v n - Aq.mulVecLin x n = 2 * y := by
        intro n
        apply hker
        have := congrFun hxb n
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this ⊢
        rw [map_sub, map_sum]
        simp only [map_mul, Aq, Ab, Matrix.of_apply, x, hlift] at this ⊢
        rw [this, sub_self]
      choose y hy using hw
      have : v = Aq.mulVecLin x + (2 : ℤ_[2]) • y := by
        funext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [← hy n]; ring
      rw [this]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) ?_
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (by simp)
  intro v
  obtain ⟨x, hx⟩ := htop (Submodule.mem_top (x := v))
  refine ⟨x, fun n => ?_⟩
  rw [← hx]
  simp [Aq, Matrix.mulVec, dotProduct]

/-! ## Data and inputs -/

/-- Data for `lem:dyadic` at each prime `p` (and `m`):
* `Mo p` is `M = S[I]`, `S = H⁰(X₀(p)_{ℤ₂}, Ω¹)`, as a `ℤ₂`-module, and `L p ⊆ Mo p` is
  `L = π^*H⁰(A_{ℤ₂}, Ω¹)` (`A_{ℤ₂}` the Néron model of the winding quotient `A`);
* `a p n ω` is the `q`-expansion coefficient `a_n(ω)` at `∞` (`ω = Σ a_n(ω) q^{n-1} dq`);
* `r p` is the rank of the free `ℤ`-module `𝕋/I ≃ 𝕋e`, and `T p n ∈ ℤ₂^{r p}` are the coordinates of
  the image of `T_n` in `𝕋/I ⊗ ℤ₂` in a fixed `ℤ`-basis `b_1, …, b_r` of `𝕋/I`;
* `pc p ω = (a₁(b_k ω))_k ∈ ℤ₂^r`, the pairing `(t, ω) ↦ a₁(tω)` against the basis;
* `cot p m ω j` is the coefficient of `ds_j` in the cotangent map of `f_m` at `m∞` applied to the
  form `ω ∈ L` (viewed as a cotangent vector of `A_{ℤ₂}` at `0`), `s_j` the formal coordinates of
  `DyadicData.s`;
* `omega p m i ∈ Mo p` is the cotangent vector at `0` (`= dg_i(0)`) from which the formal function
  `g_i` of the data `DyadicData.gval` is built;
* `gA p m i : A(ℚ) → ℤ₂` is `g_i` evaluated at the points of `A(ℚ)` reducing to `0` (junk elsewhere);
* `h p m i E j k = h_{ijk}(s(E)) ∈ ℤ₂`, where `Q_i = Σ_{j,k} s_j s_k h_{ijk}` with `h_{ijk} ∈ ℤ₂[[s]]`. -/
structure DyadicLemData (D : DyadicData) : Type 1 where
  /-- `M = S[I]` -/
  Mo : ℕ → Type
  [grpMo : ∀ p, AddCommGroup (Mo p)]
  [modMo : ∀ p, Module ℤ_[2] (Mo p)]
  /-- `L = π^*H⁰(A_{ℤ₂}, Ω¹) ⊆ M` -/
  L : (p : ℕ) → Submodule ℤ_[2] (Mo p)
  /-- the `q`-expansion coefficient `a_n` at `∞` -/
  a : (p : ℕ) → ℕ → Mo p → ℤ_[2]
  /-- the rank of `𝕋/I` -/
  r : ℕ → ℕ
  /-- the coordinates of `T_n` in `𝕋/I ⊗ ℤ₂ ≃ ℤ₂^r` -/
  T : (p : ℕ) → ℕ → Fin (r p) → ℤ_[2]
  /-- the pairing against the basis, `ω ↦ (a₁(b_k ω))_k` -/
  pc : (p : ℕ) → Mo p →ₗ[ℤ_[2]] (Fin (r p) → ℤ_[2])
  /-- the coefficients of the cotangent map of `f_m` at `m∞` (in the basis `ds_j`) -/
  cot : (p m : ℕ) → Mo p → ℕ → ℤ_[2]
  /-- the cotangent vector `dg_i(0)` of the formal function `g_i` of the data -/
  omega : (p m i : ℕ) → Mo p
  /-- `g_i` on the points of `A(ℚ)` reducing to `0` -/
  gA : (p m i : ℕ) → D.A p → ℤ_[2]
  /-- `h_{ijk}(s(E))`, the coefficients of `Q_i ∈ (s_1, …, s_m)²` evaluated at `s(E)` -/
  h : (p m i : ℕ) → D.Eff p m → ℕ → ℕ → ℤ_[2]

attribute [instance] DyadicLemData.grpMo DyadicLemData.modMo

/-- The narrower inputs of `lem:dyadic`, for the predicate `W = WindIndep`, the data `D` of
`prop:dyadic` and the data `C` above. Categories: (E) external theorem, (M) model link. -/
structure DyadicLemInputs (W : ℕ → ℕ → Prop) (D : DyadicData) (C : DyadicLemData D) : Prop where
  /-- (M) the meaning of `W p m` (`CorBoundInputs.WindIndep`: `T₁e, …, T_me` are linearly independent
  in `𝕋e/2𝕋e`), in the coordinates of `C`: via `𝕋e ≃ 𝕋/I` (`te ↦ t`), the `ℤ`-basis of `𝕋/I`, and
  `𝕋e/2𝕋e = (𝕋e ⊗ ℤ₂)/2(𝕋e ⊗ ℤ₂)`: if `Σ cₙ Tₙ ∈ 2ℤ₂^r` (`n = 1, …, m`), all `cₙ ∈ 2ℤ₂` -/
  wind : ∀ p m : ℕ, p.Prime → p ≠ 2 → W p m → ∀ c : Fin m → ℤ_[2],
    (∀ k, ∃ y, ∑ n : Fin m, c n * C.T p (n + 1) k = 2 * y) → ∀ n, ∃ y, c n = 2 * y
  /-- (E) the pairing `𝕋 ⊗ ℤ₂ × S → ℤ₂`, `(t, ω) ↦ a₁(tω)`, is perfect `[AU, Lemma 2.1]`, so
  `M = S[I] ≃ Hom(𝕋/I ⊗ ℤ₂, ℤ₂)`; only the surjectivity of `M → Hom(𝕋/I ⊗ ℤ₂, ℤ₂) ≃ ℤ₂^r` is used -/
  pc_surj : ∀ p : ℕ, p.Prime → p ≠ 2 → Function.Surjective (C.pc p)
  /-- (E) `a_n(ω) = a₁(T_n ω)` for `n ≥ 1` (the action of `T_n` on `q`-expansions, `[Diamond–Shurman,
  Proposition 5.3.1]`, formula (5.13) with `m = 1`, for `S = H⁰(X₀(p)_{ℤ₂}, Ω¹)` the cusp forms of weight 2 with `q`-expansion
  in `ℤ₂[[q]]`), written in the basis `b_k` by bilinearity of the pairing (`T_n - Σ_k T_{n,k} b_k` lies
  in `I ⊗ ℤ₂`, which kills `ω ∈ M = S[I]`) -/
  a_pc : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (n : ℕ), 1 ≤ n → ∀ ω : C.Mo p,
    C.a p n ω = ∑ k, C.T p n k * C.pc p ω k
  /-- (E) Raynaud `[AU, Appendix A, Theorem A.1]` (with `[ARS, Section 4.4]`), applied to
  `0 → IJ₀(p) → J₀(p) → A → 0` over `ℚ₂` (good reduction, ramification index `1 = 2 - 1`): the
  cokernel of the map of tangent spaces of the Néron models over `ℤ₂` is killed by `2`; dually
  `2M ⊆ L` -/
  raynaud : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ ω : C.Mo p, (2 : ℤ_[2]) • ω ∈ C.L p
  /-- (E) `[parentformal, Lemma 4.16]`: the cotangent map of `f_m` at `m∞` is
  `ω ↦ (a₁(π^*ω), −a₂(π^*ω), …, (−1)^{m−1} a_m(π^*ω))` (for `ω ∈ L`, written as `π^*ω`) -/
  parent : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ ω ∈ C.L p, ∀ j : ℕ, 1 ≤ j → j ≤ m →
    C.cot p m ω j = (-1) ^ (j - 1) * C.a p j ω
  /-- (M)+(O) (with `g_eval`, `gA_zero`, `taylor`, `Q_quad`: the paper's last sentence of `lem:dyadic`,
  the existence of the `g_i`; not conclusion-restating) how the formal functions `g_i` of the data
  `DyadicData.gval` are chosen: from a cotangent
  vector `ωᵢ = dg_i(0) ∈ L` whose image under the cotangent map of `f_m` is `2eᵢ`, whenever such a
  vector exists (the paper's "hence there are `g_1, …, g_m`"; for other `(p, m, i)` the data are
  junk) -/
  omega_choice : ∀ p m i : ℕ, p.Prime → p ≠ 2 → 1 ≤ i → i ≤ m →
    (∃ ω ∈ C.L p, ∀ j : ℕ, 1 ≤ j → j ≤ m → C.cot p m ω j = if j = i then 2 else 0) →
      C.omega p m i ∈ C.L p ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → C.cot p m (C.omega p m i) j = if j = i then 2 else 0
  /-- (M) the data `gval E i` is `g_i(f_m(E))` -/
  g_eval : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ (E : D.Eff p m) (i : ℕ), 1 ≤ i → i ≤ m →
    D.gval E i = C.gA p m i (D.fmap E)
  /-- (M) `g_i` vanishes at `0` (it is built from `ωᵢ` as a linear form in formal coordinates of
  `A_{ℤ₂}` at `0`) -/
  gA_zero : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ i : ℕ, 1 ≤ i → i ≤ m → C.gA p m i 0 = 0
  /-- (M) the Taylor expansion of `f_m^* g_i` in the formal coordinates `s_1, …, s_m` at `m∞`: its
  linear part is the cotangent map applied to `dg_i(0) = ωᵢ`, and the rest is `Q_i` (the data
  `DyadicData.Qval`), evaluated at `s(E)` -/
  taylor : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ (E : D.Eff p m) (i : ℕ), 1 ≤ i → i ≤ m →
    D.gval E i = (∑ j ∈ Finset.Icc 1 m, C.cot p m (C.omega p m i) j * D.s E j) + D.Qval E i
  /-- (M) `Q_i ∈ (s_1, …, s_m)²` with coefficients in `ℤ₂` (`f_m` is a morphism of formal schemes over
  `ℤ₂`): `Q_i = Σ_{j,k} s_j s_k h_{ijk}` with `h_{ijk} ∈ ℤ₂[[s_1, …, s_m]]`; at `s(E)` (coordinates in
  the maximal ideal, so the series converge in `ℤ₂`) -/
  Q_quad : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ (E : D.Eff p m) (i : ℕ), 1 ≤ i → i ≤ m →
    D.Qval E i = ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, D.s E j * D.s E k * C.h p m i E j k

/-! ## `lem:dyadic` -/

/-- The core of `lem:dyadic`: if `W p m`, then for each `1 ≤ i ≤ m` there is `ω ∈ L` whose image under
the cotangent map of `f_m` is `2eᵢ` (the image of the cotangent map contains `2ℤ₂^m`). -/
theorem exists_cot {W : ℕ → ℕ → Prop} {D : DyadicData} {C : DyadicLemData D}
    (I : DyadicLemInputs W D C) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hW : W p m) (i : ℕ) :
    ∃ ω ∈ C.L p, ∀ j : ℕ, 1 ≤ j → j ≤ m → C.cot p m ω j = if j = i then 2 else 0 := by
  classical
  -- `M → ℤ₂^m`, `ω ↦ (a_n(ω))_n`, is surjective
  obtain ⟨x, hx⟩ := surj_of_indep (fun n : Fin m => C.T p (n + 1)) (I.wind p m hp hp2 hW)
    (fun n => (-1) ^ (n : ℕ) * if (n : ℕ) + 1 = i then 1 else 0)
  obtain ⟨ω₀, hω₀⟩ := I.pc_surj p hp hp2 x
  refine ⟨(2 : ℤ_[2]) • ω₀, I.raynaud p hp hp2 ω₀, fun j hj1 hj2 => ?_⟩
  rw [I.parent p m hp hp2 _ (I.raynaud p hp hp2 ω₀) j hj1 hj2, I.a_pc p hp hp2 j hj1, map_smul, hω₀]
  have hn : j - 1 < m := by omega
  have key := hx ⟨j - 1, hn⟩
  simp only [Nat.sub_add_cancel hj1] at key
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ k, C.T p j k * (2 * x k) = 2 * ∑ k, C.T p j k * x k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, key]
  have hsq : ((-1 : ℤ_[2]) ^ (j - 1)) * (-1) ^ (j - 1) = 1 := by
    rw [← mul_pow]; norm_num
  by_cases h : j = i
  · subst h; simp only [ite_true, mul_one]; linear_combination 2 * hsq
  · simp only [h, ite_false, mul_zero]

/-- **The field `DyadicRest.dyadic_lemma`** (`Stage3/Lemmas/Dyadic.lean`, `lem:dyadic`), exactly its
type, from `DyadicLemInputs W D C`. -/
theorem dyadic_lemma_of {W : ℕ → ℕ → Prop} {D : DyadicData} {C : DyadicLemData D}
    (I : DyadicLemInputs W D C) :
    ∀ p m : ℕ, p.Prime → p ≠ 2 → W p m → ∀ (E : D.Eff p m) (i : ℕ), 1 ≤ i → i ≤ m →
      (D.fmap E = 0 → D.gval E i = 0) ∧ D.gval E i = 2 * D.s E i + D.Qval E i ∧
        ∀ c : ℝ, (∀ j, 1 ≤ j → j ≤ m → ‖D.s E j‖ ≤ c) → ‖D.Qval E i‖ ≤ c ^ 2 := by
  classical
  intro p m hp hp2 hW E i hi1 him
  have hexp := I.taylor p m hp hp2 E i hi1 him
  have hg0 : D.fmap E = 0 → D.gval E i = 0 := fun h0 => by
    rw [I.g_eval p m hp hp2 E i hi1 him, h0, I.gA_zero p m hp hp2 i hi1 him]
  -- the ultrametric estimate of `Q_i(s(E))`
  have hQ : ∀ c : ℝ, (∀ j, 1 ≤ j → j ≤ m → ‖D.s E j‖ ≤ c) → ‖D.Qval E i‖ ≤ c ^ 2 := by
    intro c hc
    have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hc i hi1 him)
    rw [I.Q_quad p m hp hp2 E i hi1 him]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg c) fun j hj => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg c) fun k hk => ?_
    rw [Finset.mem_Icc] at hj hk
    rw [norm_mul, norm_mul, sq]
    have h1 := hc j hj.1 hj.2
    have h2 := hc k hk.1 hk.2
    have h3 := PadicInt.norm_le_one (C.h p m i E j k)
    calc ‖D.s E j‖ * ‖D.s E k‖ * ‖C.h p m i E j k‖ ≤ ‖D.s E j‖ * ‖D.s E k‖ * 1 := by
          gcongr
      _ ≤ c * c := by rw [mul_one]; exact mul_le_mul h1 h2 (norm_nonneg _) hc0
  obtain ⟨_, hcot⟩ := I.omega_choice p m i hp hp2 hi1 him (exists_cot I hp hp2 hW i)
  refine ⟨hg0, ?_, hQ⟩
  have hsum : ∑ j ∈ Finset.Icc 1 m, C.cot p m (C.omega p m i) j * D.s E j = 2 * D.s E i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Icc.mpr ⟨hi1, him⟩)]
    · simp [hcot i hi1 him]
    · intro j hj hji
      rw [Finset.mem_Icc] at hj
      simp [hcot j hj.1 hj.2, hji]
  rw [hexp, hsum]

/-- `DyadicRest` (the inputs of `prop:dyadic` other than `lem:onecusp`) with the (O) field
`dyadic_lemma` replaced by `DyadicLemInputs`. -/
structure DyadicRestB (W : ℕ → ℕ → Prop) (D : DyadicData) : Type 1 where
  /-- the data of `lem:dyadic` -/
  C : DyadicLemData D
  /-- (E) as `DyadicRest.A_finite` -/
  A_finite : ∀ p : ℕ, p.Prime → p ≠ 2 → Finite (D.A p)
  /-- (E) as `DyadicRest.ker_two` -/
  ker_two : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : D.A p, IsOfFinAddOrder a → D.redA p a = 0 → 2 • a = 0
  /-- (M) as `DyadicRest.red_f` -/
  red_f : ∀ {p k : ℕ} (E : D.Eff p k), D.redA p (D.fmap E) = 0
  /-- (M) as `DyadicRest.f_dbl` -/
  f_dbl : ∀ {p k : ℕ} (E : D.Eff p k), D.fmap (D.dbl E) = 2 • D.fmap E
  /-- (M) as `DyadicRest.ED_mod2` -/
  ED_mod2 : ∀ {p k : ℕ} (E : D.Eff p k), ∃ F : Polynomial ℤ_[2], D.ED E = 1 + Polynomial.C 2 * F
  /-- (M) as `DyadicRest.ED_dbl` -/
  ED_dbl : ∀ {p k : ℕ} (E : D.Eff p k), D.ED (D.dbl E) = D.ED E ^ 2
  /-- (M) as `DyadicRest.s_coeff` -/
  s_coeff : ∀ {p k : ℕ} (E : D.Eff p k) (i : ℕ), D.s E i = (-1) ^ i * (D.ED E).coeff i
  /-- (M) as `DyadicRest.s_ne` -/
  s_ne : ∀ {p k : ℕ} (E : D.Eff p k), E ≠ D.inf p k → ∃ i, 1 ≤ i ∧ i ≤ k ∧ D.s E i ≠ 0
  /-- (E), (M) the narrower inputs of `lem:dyadic` -/
  lem : DyadicLemInputs W D C

/-- `DyadicRest` from `DyadicRestB` (the field `dyadic_lemma` by `dyadic_lemma_of`). -/
theorem DyadicRestB.toRest {W : ℕ → ℕ → Prop} {D : DyadicData} (R : DyadicRestB W D) :
    DyadicRest W D :=
  ⟨R.A_finite, R.ker_two, R.red_f, R.f_dbl, R.ED_mod2, R.ED_dbl, R.s_coeff, R.s_ne,
    dyadic_lemma_of R.lem⟩

end Paper57.Stage3.Narrow.DyadicLemma
