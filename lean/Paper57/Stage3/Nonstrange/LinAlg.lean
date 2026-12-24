import Mathlib

/-!
# Paper 57, Stage 3 (track E): the linear algebra of `lem:nonstrange`

`Overleaf manuscript/sections/04_global.tex:140` (`lem:nonstrange`, manuscript `d0a14d8`) and its proof
(line 144): if `e', T e', …, T^{k-1} e'` are linearly independent in the cuspidal subspace `V₀` of
dimension `k`, then `e'` generates `V₀` as a module over the Hecke algebra, so its projection to every
eigenspace is non-zero.

General form proved here, over any field `K`, with no inputs:

* `span_krylov_eq_top`: if `finrank K V = k` and the Krylov vectors `krylov T e k` are linearly
  independent, then they span `V` (`e` is a cyclic vector of `T`);
* `eq_top_of_mem`, `projectionOnto_ne_zero`: for every decomposition `V = W₁ ⊕ W₂` with `W₂`
  `T`-stable (in particular every decomposition into `T`-stable summands) and `W₁ ≠ 0`, the projection
  of `e` to `W₁` along `W₂` is non-zero; `not_mem_iSup_ne`: the same for an independent family of
  `T`-stable summands (e.g. the Hecke eigenspaces);
* `apply_eq_zero_of_mem_span`, `eq_zero_of_commute`: a linear map `π` commuting with `T` and killing
  `e` kills the span of the Krylov vectors; for the Hecke algebra (`eq_zero_of_mem_comm`): in a
  commutative subalgebra containing `T`, the only element killing `e` is `0` (applied to the
  eigenspace projections, which are elements of the Hecke algebra, or commute with it);
* `exists_rec_of_not_linearIndependent`: if the Krylov vectors are dependent, then
  `T^m e ∈ span(e, …, T^{m-1} e)` for some `m < k` (used for the certificate step, `Cert.lean`).
-/

namespace Paper57.Stage3.Nonstrange

open Module Submodule Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Krylov vectors `e, T e, …, T^{k-1} e`. -/
def krylov (T : Module.End K V) (e : V) (k : ℕ) : Fin k → V := fun i => (T ^ (i : ℕ)) e

/-- A `T`-stable submodule containing `e` contains every `T^i e`. -/
theorem pow_apply_mem {T : Module.End K V} {e : V} {W : Submodule K V}
    (hT : ∀ v ∈ W, T v ∈ W) (he : e ∈ W) (i : ℕ) : (T ^ i) e ∈ W := by
  induction i with
  | zero => simpa using he
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih

/-- A `T`-stable submodule containing `e` contains the span of the Krylov vectors. -/
theorem span_krylov_le {T : Module.End K V} {e : V} {W : Submodule K V}
    (hT : ∀ v ∈ W, T v ∈ W) (he : e ∈ W) (k : ℕ) :
    span K (Set.range (krylov T e k)) ≤ W := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  exact pow_apply_mem hT he i

/-- **Cyclic vector.** If `dim V = k` and `e, T e, …, T^{k-1} e` are linearly independent, they span
`V`. -/
theorem span_krylov_eq_top [FiniteDimensional K V] {T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k)) :
    span K (Set.range (krylov T e k)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, hk]

/-- If `e` lies in a `T`-stable submodule `W`, then `W = V`. -/
theorem eq_top_of_mem [FiniteDimensional K V] {T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k)) {W : Submodule K V}
    (hT : ∀ v ∈ W, T v ∈ W) (he : e ∈ W) : W = ⊤ :=
  top_le_iff.mp ((span_krylov_eq_top hk hli).symm.le.trans (span_krylov_le hT he k))

/-- **Projections to summands.** For a decomposition `V = W₁ ⊕ W₂` with `W₂` stable under `T` (for
example a decomposition into `T`-stable summands) and `W₁ ≠ 0`, the projection of `e` to `W₁` along
`W₂` is non-zero. -/
theorem projectionOnto_ne_zero [FiniteDimensional K V] {T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k)) {W₁ W₂ : Submodule K V}
    (h : IsCompl W₁ W₂) (hT : ∀ v ∈ W₂, T v ∈ W₂) (hW₁ : W₁ ≠ ⊥) :
    W₁.projectionOnto W₂ h e ≠ 0 := by
  intro h0
  rw [Submodule.projectionOnto_apply_eq_zero_iff] at h0
  have htop := eq_top_of_mem hk hli hT h0
  exact hW₁ (by simpa [htop] using h.inf_eq_bot)

/-- **Decompositions into several summands.** For an independent family `W i` of `T`-stable
submodules (e.g. a direct sum decomposition `V = ⨁ W i` into `T`-stable summands, such as the
eigenspaces of the Hecke algebra) and `W i ≠ 0`, the vector `e` does not lie in `⨆_{j ≠ i} W j`, i.e.
its component in `W i` is non-zero. -/
theorem not_mem_iSup_ne [FiniteDimensional K V] {T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k)) {ι : Type*}
    {W : ι → Submodule K V} (hind : iSupIndep W) (hT : ∀ i, ∀ v ∈ W i, T v ∈ W i) {i : ι}
    (hi : W i ≠ ⊥) : e ∉ ⨆ (j) (_ : j ≠ i), W j := by
  intro he
  have hstab : ∀ v ∈ ⨆ (j) (_ : j ≠ i), W j, T v ∈ ⨆ (j) (_ : j ≠ i), W j := by
    intro v hv
    have hle : (⨆ (j) (_ : j ≠ i), W j) ≤ (⨆ (j) (_ : j ≠ i), W j).comap T := by
      refine iSup₂_le fun j hj => ?_
      intro w hw
      exact (le_iSup₂ (f := fun j (_ : j ≠ i) => W j) j hj) (hT j w hw)
    exact hle hv
  have htop := eq_top_of_mem hk hli hstab he
  have hdis := hind i
  rw [htop, disjoint_top] at hdis
  exact hi hdis

/-- A linear map commuting with `T` and killing `e` kills the span of the Krylov vectors. -/
theorem apply_eq_zero_of_mem_span {π T : Module.End K V} {e : V} (hc : Commute π T)
    (he : π e = 0) {k : ℕ} {v : V} (hv : v ∈ span K (Set.range (krylov T e k))) : π v = 0 := by
  have hle : span K (Set.range (krylov T e k)) ≤ LinearMap.ker π := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    show π ((T ^ (i : ℕ)) e) = 0
    rw [← mul_apply_eq_comp, (hc.pow_right (i : ℕ)).eq, mul_apply_eq_comp, he, map_zero]
  exact hle hv

/-- If `e` is a cyclic vector (`dim V = k`, Krylov vectors independent), every linear map commuting
with `T` and killing `e` is `0`. -/
theorem eq_zero_of_commute [FiniteDimensional K V] {π T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k)) (hc : Commute π T)
    (he : π e = 0) : π = 0 := by
  ext v
  exact apply_eq_zero_of_mem_span hc he (by rw [span_krylov_eq_top hk hli]; trivial)

/-- **Hecke-algebra form.** If `𝕋` is a commutative subalgebra of `End V` containing `T` (e.g. the
Hecke algebra and `T = T₂`), and `e` is a cyclic vector of `T`, then no non-zero element of `𝕋` kills
`e`; in particular the projection of `e` to every non-zero eigenspace (an idempotent of `𝕋`) is
non-zero. -/
theorem eq_zero_of_mem_comm [FiniteDimensional K V] {T : Module.End K V} {e : V} {k : ℕ}
    (hk : finrank K V = k) (hli : LinearIndependent K (krylov T e k))
    (𝕋 : Subalgebra K (Module.End K V)) (hcomm : ∀ a ∈ 𝕋, ∀ b ∈ 𝕋, Commute a b) (hT : T ∈ 𝕋)
    {π : Module.End K V} (hπ : π ∈ 𝕋) (he : π e = 0) : π = 0 :=
  eq_zero_of_commute hk hli (hcomm π hπ T hT) he

/-- An element of the subalgebra generated by a set `s` commutes with every `π` commuting with `s`. -/
theorem commute_of_mem_adjoin {s : Set (Module.End K V)} {π a : Module.End K V}
    (hs : ∀ b ∈ s, Commute π b) (ha : a ∈ Algebra.adjoin K s) : Commute π a := by
  have hle : Algebra.adjoin K s ≤ Subalgebra.centralizer K {π} := by
    apply Algebra.adjoin_le
    intro b hb
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact (hs b hb).eq
  have := hle ha
  rw [Subalgebra.mem_centralizer_iff] at this
  exact this π rfl

/-- **Dependence gives a recurrence.** If `e, T e, …, T^{k-1} e` are linearly dependent, then for
some `m < k`, `T^m e` is a linear combination of `e, …, T^{m-1} e`. -/
theorem exists_rec_of_not_linearIndependent {T : Module.End K V} {e : V} {k : ℕ}
    (h : ¬ LinearIndependent K (krylov T e k)) :
    ∃ m < k, ∃ c : ℕ → K, (T ^ m) e = ∑ j ∈ Finset.range m, c j • (T ^ j) e := by
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hsum, i₀, hi₀⟩ := h
  -- the polynomial `P = ∑ g i X^i`
  let g' : ℕ → K := fun j => if hj : j < k then g ⟨j, hj⟩ else 0
  let P : K[X] := ∑ j ∈ Finset.range k, C (g' j) * X ^ j
  have hcoeff : ∀ j, P.coeff j = if j < k then g' j else 0 := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hP0 : P ≠ 0 := by
    intro hP
    apply hi₀
    have := hcoeff i₀
    rw [hP, coeff_zero] at this
    simp only [g', i₀.isLt] at this
    simpa using this.symm
  have hdeg : P.natDegree < k := by
    rcases Nat.lt_or_ge P.natDegree k with h | h
    · exact h
    · exfalso
      have := hcoeff P.natDegree
      simp only [show ¬ P.natDegree < k by omega, ↓reduceIte] at this
      exact (leadingCoeff_ne_zero.mpr hP0) this
  have haeval : aeval T P e = 0 := by
    have : aeval T P = ∑ j ∈ Finset.range k, g' j • T ^ j := by
      simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [this, LinearMap.sum_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (g' j • T ^ j) e) k]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g', krylov]
  set m := P.natDegree with hm
  set a := P.leadingCoeff with ha
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  refine ⟨m, hdeg, fun j => -(P.coeff j) / a, ?_⟩
  have hsplit : aeval T P e = ∑ j ∈ Finset.range m, P.coeff j • (T ^ j) e + a • (T ^ m) e := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  rw [haeval] at hsplit
  have : (T ^ m) e = a⁻¹ • (a • (T ^ m) e) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
  rw [this, eq_neg_of_add_eq_zero_right hsplit.symm, smul_neg, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul, ← neg_smul]
  congr 1
  field_simp

end Paper57.Stage3.Nonstrange
