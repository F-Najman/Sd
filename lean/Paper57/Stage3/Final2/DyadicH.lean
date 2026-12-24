import Paper57.Stage3.Narrow.Bundles

/-!
# Paper 57, Stage 3, track H: the choice of the `g_i` in `lem:dyadic`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, last sentences of the proof of `lem:dyadic`:

> The cotangent map of `f_m` at `m∞` is `ω ↦ (a₁(π^*ω), −a₂(π^*ω), …, (−1)^{m−1} a_m(π^*ω))`
> [parentformal, Lemma 4.16], so by the two previous paragraphs its image contains `2ℤ₂^m`. Hence there
> are `g_1, …, g_m` as required.

Track D's `DyadicLemma.DyadicLemInputs` (inside `Narrow.DyadicInputsD`, the former field `CorBoundInputs4.dyadicIn` (now `dyadicH`) of
`Final.lean`) has the data `omega`, `gA`, `h` of `DyadicLemData` and `gval`, `Qval` of `DyadicData` free, and the
(M)+(O) fields `omega_choice` (the data are chosen as the paper says whenever possible), `g_eval`, `gA_zero`,
`taylor`, `Q_quad` (review D, should-fix 6). Here these data are **constructed** and the five fields are
**proved**:

* `DyadicLemDataH D₀`: as `DyadicLemData` without `omega`, `gA`, `h`, with formal coordinates `w_l`
  (`l < n p`) of the Néron model `A_{ℤ₂}` at `0`: their cotangent vectors `dw_l(0)`, viewed in
  `L = π^*H⁰(A_{ℤ₂}, Ω¹)`, their values on `A(ℚ)` and the quadratic coefficients of the Taylor expansion of
  `f_m^*w_l` in the coordinates `s_j` at `m∞`.
* `coef` (**the choice of the `g_i`**, by `Classical.choose` on a proved existence): `c ∈ ℤ₂^{n}` with
  `cot(Σ_l c_l dw_l) = 2eᵢ` if there is one; `g_i = Σ_l c_l w_l`, `ωᵢ = Σ_l c_l dw_l`. Under `W p m` it exists
  (track D's `exists_cot` gives `ω ∈ L`, and `ω = Σ_l c_l dw_l` by the (M) field `dw_span`).
* `toData D₀ C : DyadicData` is `D₀` with `gval E i = g_i(f_m(E))` and `Qval E i = Σ_l c_l Q_l(s(E))`; `C.toC`
  is track D's `DyadicLemData`. Proved: `toLemInputs : DyadicLemInputsH W D₀ C → DyadicLemInputs W (toData D₀ C)
  C.toC` (`omega_choice`, `g_eval`, `gA_zero`, `taylor`, `Q_quad` from the narrower (M) fields; the linearity
  of the cotangent map on `L` (`cot_sum`) from Parent's formula and `a_n(ω) = a₁(T_n ω)`).
* Bundles: `DyadicRestH W D₀` (`DyadicRestB` over `D₀` with `C`, `lem` narrowed; `toB`) and `DyadicInputsH W`
  (`Narrow.DyadicInputsD W` with `D₀` and the constructed `D`; `DyadicInputsH.toD : DyadicInputsD W`,
  exactly the type of the former field `CorBoundInputs4.dyadicIn`; since e2e6f99 the field is `dyadicH : DyadicInputsH` and `Final.lean` applies `toD`). The fields `gval`, `Qval` of `D₀` are not used
  (they are replaced in `toData`); `oc : OnecuspInputs D₀` does not involve them.

New inputs, all (M): `dw_mem`, `dw_span` (the cotangent space of `A_{ℤ₂}` at `0` is free with basis the
`dw_l(0)`, identified via the invariant differentials with `H⁰(A_{ℤ₂}, Ω¹)`, and `π^*` maps it onto `L`),
`wA_zero` (`w_l(0) = 0`), `taylor_w` (Taylor expansion of `f_m^*w_l`: linear part the cotangent map, the rest
in `(s)²` with coefficients in `ℤ₂`).
-/

namespace Paper57.Stage3.Final2.DyadicH

open Paper57 Paper57.Stage3.Lemmas.Dyadic Paper57.Stage3.Narrow.DyadicLemma

/-! ## Data -/

/-- Data for `lem:dyadic`: as track D's `DyadicLemData` (`Mo`, `L`, `a`, `r`, `T`, `pc`, `cot` with the
same meaning) without `omega`, `gA`, `h`, with formal coordinates `w_1, …, w_n` (`n = n p = dim A`) of
`A_{ℤ₂}` at `0`:
* `dw p l ∈ Mo p` is `π^*` of the invariant differential whose value at `0` is `dw_l(0)`;
* `wA p l : A(ℚ) → ℤ₂` is `w_l` on the points of `A(ℚ)` reducing to `0` (junk elsewhere);
* `hw p m l E j k = h_{ljk}(s(E))`, where `f_m^*w_l = Σ_j cot(dw_l)_j s_j + Σ_{j,k} s_j s_k h_{ljk}` with
  `h_{ljk} ∈ ℤ₂[[s]]`. -/
structure DyadicLemDataH (D₀ : DyadicData) : Type 1 where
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
  /-- `dim A` -/
  n : ℕ → ℕ
  /-- `π^*` of the invariant differential with value `dw_l(0)` at `0` -/
  dw : (p : ℕ) → Fin (n p) → Mo p
  /-- `w_l` on the points of `A(ℚ)` reducing to `0` -/
  wA : (p : ℕ) → Fin (n p) → D₀.A p → ℤ_[2]
  /-- `h_{ljk}(s(E))`, the coefficients of the part of `f_m^*w_l` in `(s_1, …, s_m)²`, at `s(E)` -/
  hw : (p m : ℕ) → Fin (n p) → D₀.Eff p m → ℕ → ℕ → ℤ_[2]

attribute [instance] DyadicLemDataH.grpMo DyadicLemDataH.modMo

namespace DyadicLemDataH

variable {D₀ : DyadicData} (C : DyadicLemDataH D₀)

open Classical in
/-- **The choice of the `g_i`**: coefficients `c` with `cot(Σ_l c_l dw_l)_j = 2δ_{ij}` for `1 ≤ j ≤ m`, if
there are any (under `W p m` there are, `coef_spec`), `0` otherwise. -/
noncomputable def coef (p m i : ℕ) : Fin (C.n p) → ℤ_[2] :=
  if h : ∃ c : Fin (C.n p) → ℤ_[2], ∀ j : ℕ, 1 ≤ j → j ≤ m →
      C.cot p m (∑ l, c l • C.dw p l) j = if j = i then 2 else 0 then h.choose else 0

/-- `ωᵢ = dg_i(0) = Σ_l c_l dw_l` -/
noncomputable def omega (p m i : ℕ) : C.Mo p := ∑ l, C.coef p m i l • C.dw p l

/-- `g_i = Σ_l c_l w_l` on the points of `A(ℚ)` reducing to `0` -/
noncomputable def gA (p m i : ℕ) (P : D₀.A p) : ℤ_[2] := ∑ l, C.coef p m i l * C.wA p l P

/-- `h_{ijk} = Σ_l c_l h_{ljk}` -/
noncomputable def h (p m i : ℕ) (E : D₀.Eff p m) (j k : ℕ) : ℤ_[2] :=
  ∑ l, C.coef p m i l * C.hw p m l E j k

/-- `Q_l(s(E)) = Σ_{j,k} s_j s_k h_{ljk}`, the part of `f_m^*w_l` in `(s)²`, at `s(E)` -/
noncomputable def Qw (p m : ℕ) (l : Fin (C.n p)) (E : D₀.Eff p m) : ℤ_[2] :=
  ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, D₀.s E j * D₀.s E k * C.hw p m l E j k

end DyadicLemDataH

/-- `D₀` with `gval E i = g_i(f_m(E))` and `Qval E i = Σ_l c_l Q_l(s(E))` (the part of `f_m^*g_i` in `(s)²`). -/
noncomputable def toData (D₀ : DyadicData) (C : DyadicLemDataH D₀) : DyadicData :=
  { D₀ with
    gval := fun {p k} E i => C.gA p k i (D₀.fmap E)
    Qval := fun {p k} E i => ∑ l, C.coef p k i l * C.Qw p k l E }

/-- Track D's `DyadicLemData` for `toData D₀ C`. -/
noncomputable def DyadicLemDataH.toC {D₀ : DyadicData} (C : DyadicLemDataH D₀) :
    DyadicLemData (toData D₀ C) where
  Mo := C.Mo
  L := C.L
  a := C.a
  r := C.r
  T := C.T
  pc := C.pc
  cot := C.cot
  omega := C.omega
  gA := C.gA
  h := C.h

/-! ## Inputs -/

/-- The narrower inputs of `lem:dyadic`: track D's (E) fields `wind` ((M)), `pc_surj`, `a_pc`, `raynaud`,
`parent` unchanged, and in place of `omega_choice`, `g_eval`, `gA_zero`, `taylor`, `Q_quad` the (M) facts
`dw_mem`, `dw_span`, `wA_zero`, `taylor_w` about formal coordinates of `A_{ℤ₂}` at `0`. Categories: (E)
external theorem, (M) model link. -/
structure DyadicLemInputsH (W : ℕ → ℕ → Prop) (D₀ : DyadicData) (C : DyadicLemDataH D₀) : Prop where
  /-- (M) as `DyadicLemInputs.wind` (the meaning of `W p m` in the coordinates of `C`) -/
  wind : ∀ p m : ℕ, p.Prime → p ≠ 2 → W p m → ∀ c : Fin m → ℤ_[2],
    (∀ k, ∃ y, ∑ n : Fin m, c n * C.T p (n + 1) k = 2 * y) → ∀ n, ∃ y, c n = 2 * y
  /-- (E) as `DyadicLemInputs.pc_surj` (`[AU, Lemma 2.1]`, surjectivity only; pinpoint UNVERIFIED: no local
  copy, review D) -/
  pc_surj : ∀ p : ℕ, p.Prime → p ≠ 2 → Function.Surjective (C.pc p)
  /-- (E) as `DyadicLemInputs.a_pc` (`a_n(ω) = a₁(T_n ω)`, `[Diamond–Shurman, Proposition 5.3.1]`, formula
  (5.13) with `m = 1`; checked by track H in `Diamond, Shurman - A First Course in Modular
  Forms.pdf`) -/
  a_pc : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (n : ℕ), 1 ≤ n → ∀ ω : C.Mo p,
    C.a p n ω = ∑ k, C.T p n k * C.pc p ω k
  /-- (E) as `DyadicLemInputs.raynaud` (`[AU, Appendix A, Theorem A.1]`, `[ARS, Section 4.4]`; pinpoints
  UNVERIFIED: no local copy, review D): `2M ⊆ L` -/
  raynaud : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ ω : C.Mo p, (2 : ℤ_[2]) • ω ∈ C.L p
  /-- (E) as `DyadicLemInputs.parent` (`[parentformal, Lemma 4.16]`; pinpoint UNVERIFIED: no local copy,
  review D) -/
  parent : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ ω ∈ C.L p, ∀ j : ℕ, 1 ≤ j → j ≤ m →
    C.cot p m ω j = (-1) ^ (j - 1) * C.a p j ω
  /-- (M) `π^*` of the invariant differentials lies in `L = π^*H⁰(A_{ℤ₂}, Ω¹)` -/
  dw_mem : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ l, C.dw p l ∈ C.L p
  /-- (M) `L` is spanned by the `dw_l`: the cotangent space of `A_{ℤ₂}` at `0` is free over `ℤ₂` with basis
  the `dw_l(0)` (`w_l` formal coordinates of the smooth `A_{ℤ₂}` at `0`), it is identified with
  `H⁰(A_{ℤ₂}, Ω¹)` by the invariant differentials, and `L` is the image of `H⁰(A_{ℤ₂}, Ω¹)` under `π^*` -/
  dw_span : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ ω ∈ C.L p, ∃ c : Fin (C.n p) → ℤ_[2], ω = ∑ l, c l • C.dw p l
  /-- (M) the formal coordinates vanish at `0` -/
  wA_zero : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ l, C.wA p l 0 = 0
  /-- (M) the Taylor expansion of `f_m^*w_l` in the formal coordinates `s_1, …, s_m` at `m∞` (`f_m` is a
  morphism of formal schemes over `ℤ₂` with `f_m(m∞) = 0`): no constant term, linear part the cotangent
  map applied to `dw_l(0)` (definition of `cot`), the rest `Σ_{j,k} s_j s_k h_{ljk}` with
  `h_{ljk} ∈ ℤ₂[[s]]`; evaluated at `s(E)` (in the maximal ideal, so the series converge in `ℤ₂`) -/
  taylor_w : ∀ p m : ℕ, p.Prime → p ≠ 2 → ∀ (E : D₀.Eff p m) (l : Fin (C.n p)),
    C.wA p l (D₀.fmap E) = (∑ j ∈ Finset.Icc 1 m, C.cot p m (C.dw p l) j * D₀.s E j) +
      ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, D₀.s E j * D₀.s E k * C.hw p m l E j k

variable {W : ℕ → ℕ → Prop} {D₀ : DyadicData} {C : DyadicLemDataH D₀}

/-- The cotangent map is linear on the combinations of the `dw_l` (from Parent's formula and
`a_n(ω) = Σ_k T_{n,k} a₁(b_k ω)`, `pc` linear). -/
theorem cot_sum (I : DyadicLemInputsH W D₀ C) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (c : Fin (C.n p) → ℤ_[2]) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    C.cot p m (∑ l, c l • C.dw p l) j = ∑ l, c l * C.cot p m (C.dw p l) j := by
  have hL : ∑ l, c l • C.dw p l ∈ C.L p :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (I.dw_mem p hp hp2 l)
  have hl : ∀ l, C.cot p m (C.dw p l) j = (-1) ^ (j - 1) * ∑ k, C.T p j k * C.pc p (C.dw p l) k :=
    fun l => by rw [I.parent p m hp hp2 _ (I.dw_mem p hp hp2 l) j hj1 hjm, I.a_pc p hp hp2 j hj1]
  rw [I.parent p m hp hp2 _ hL j hj1 hjm, I.a_pc p hp hp2 j hj1]
  simp only [hl, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Under `W p m`, the chosen coefficients satisfy `cot(ωᵢ) = 2eᵢ` (track D's `exists_cot` with
`dw_span`). -/
theorem coef_spec (I : DyadicLemInputsH W D₀ C) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ)
    (hex : ∃ ω ∈ C.L p, ∀ j : ℕ, 1 ≤ j → j ≤ m → C.cot p m ω j = if j = i then 2 else 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → C.cot p m (C.omega p m i) j = if j = i then 2 else 0 := by
  obtain ⟨ω, hω, hcot⟩ := hex
  obtain ⟨c, rfl⟩ := I.dw_span p hp hp2 ω hω
  have hc : ∃ c : Fin (C.n p) → ℤ_[2], ∀ j : ℕ, 1 ≤ j → j ≤ m →
      C.cot p m (∑ l, c l • C.dw p l) j = if j = i then 2 else 0 := ⟨c, hcot⟩
  unfold DyadicLemDataH.omega DyadicLemDataH.coef
  rw [dite_eq_left hc]
  exact hc.choose_spec

/-- **Track D's `DyadicLemInputs`** for the constructed data: `omega_choice`, `g_eval`, `gA_zero`,
`taylor`, `Q_quad` proved; the (E) fields and `wind` copied. -/
theorem toLemInputs (I : DyadicLemInputsH W D₀ C) : DyadicLemInputs W (toData D₀ C) C.toC where
  wind := I.wind
  pc_surj := I.pc_surj
  a_pc := I.a_pc
  raynaud := I.raynaud
  parent := I.parent
  omega_choice := fun p m i hp hp2 _ _ hex => by
    refine ⟨?_, coef_spec I hp hp2 i hex⟩
    change ∑ l, C.coef p m i l • C.dw p l ∈ C.L p
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (I.dw_mem p hp hp2 l)
  g_eval := fun _ _ _ _ _ _ _ _ => rfl
  gA_zero := fun p m hp hp2 i _ _ => by
    change ∑ l, C.coef p m i l * C.wA p l 0 = 0
    simp [I.wA_zero p hp hp2]
  taylor := fun p m hp hp2 E i _ _ => by
    change ∑ l, C.coef p m i l * C.wA p l (D₀.fmap E) =
      (∑ j ∈ Finset.Icc 1 m, C.cot p m (C.omega p m i) j * D₀.s E j) +
        ∑ l, C.coef p m i l * C.Qw p m l E
    have hcot : ∀ j ∈ Finset.Icc 1 m, C.cot p m (C.omega p m i) j * D₀.s E j =
        ∑ l, C.coef p m i l * (C.cot p m (C.dw p l) j * D₀.s E j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      unfold DyadicLemDataH.omega
      rw [cot_sum I hp hp2 _ hj.1 hj.2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hcot, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [I.taylor_w p m hp hp2 E l, mul_add, Finset.mul_sum]
    rfl
  Q_quad := fun p m _ _ E i _ _ => by
    change ∑ l, C.coef p m i l * C.Qw p m l E =
      ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, D₀.s E j * D₀.s E k * C.h p m i E j k
    unfold DyadicLemDataH.Qw DyadicLemDataH.h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-! ## Bundles -/

/-- Track D's `DyadicRestB` over `D₀`, with the data `C` and the inputs `lem` narrowed. -/
structure DyadicRestH (W : ℕ → ℕ → Prop) (D₀ : DyadicData) : Type 1 where
  /-- the data of `lem:dyadic` -/
  C : DyadicLemDataH D₀
  /-- (E) as `DyadicRest.A_finite` -/
  A_finite : ∀ p : ℕ, p.Prime → p ≠ 2 → Finite (D₀.A p)
  /-- (E) as `DyadicRest.ker_two` -/
  ker_two : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : D₀.A p, IsOfFinAddOrder a → D₀.redA p a = 0 → 2 • a = 0
  /-- (M) as `DyadicRest.red_f` -/
  red_f : ∀ {p k : ℕ} (E : D₀.Eff p k), D₀.redA p (D₀.fmap E) = 0
  /-- (M) as `DyadicRest.f_dbl` -/
  f_dbl : ∀ {p k : ℕ} (E : D₀.Eff p k), D₀.fmap (D₀.dbl E) = 2 • D₀.fmap E
  /-- (M) as `DyadicRest.ED_mod2` -/
  ED_mod2 : ∀ {p k : ℕ} (E : D₀.Eff p k), ∃ F : Polynomial ℤ_[2], D₀.ED E = 1 + Polynomial.C 2 * F
  /-- (M) as `DyadicRest.ED_dbl` -/
  ED_dbl : ∀ {p k : ℕ} (E : D₀.Eff p k), D₀.ED (D₀.dbl E) = D₀.ED E ^ 2
  /-- (M) as `DyadicRest.s_coeff` -/
  s_coeff : ∀ {p k : ℕ} (E : D₀.Eff p k) (i : ℕ), D₀.s E i = (-1) ^ i * (D₀.ED E).coeff i
  /-- (M) as `DyadicRest.s_ne` -/
  s_ne : ∀ {p k : ℕ} (E : D₀.Eff p k), E ≠ D₀.inf p k → ∃ i, 1 ≤ i ∧ i ≤ k ∧ D₀.s E i ≠ 0
  /-- (E), (M) the narrower inputs of `lem:dyadic` -/
  lem : DyadicLemInputsH W D₀ C

/-- Track D's `DyadicRestB` for the constructed data `toData D₀ R.C`. -/
noncomputable def DyadicRestH.toB (R : DyadicRestH W D₀) : DyadicRestB W (toData D₀ R.C) where
  C := R.C.toC
  A_finite := R.A_finite
  ker_two := R.ker_two
  red_f := R.red_f
  f_dbl := R.f_dbl
  ED_mod2 := R.ED_mod2
  ED_dbl := R.ED_dbl
  s_coeff := R.s_coeff
  s_ne := R.s_ne
  lem := toLemInputs R.lem

/-- Track D's `Narrow.DyadicInputsD` with `D` built from `D₀` (its `gval`, `Qval` replaced, `toData`) and
`restB` narrowed to `DyadicRestH`. -/
structure DyadicInputsH (W : ℕ → ℕ → Prop) : Type 1 where
  /-- the data of `prop:dyadic` (the fields `gval`, `Qval` are not used: they are replaced in `toData`) -/
  D₀ : DyadicData
  /-- the narrower inputs of `lem:onecusp` ((E), (M)), as `DyadicInputsD.oc` (they do not involve `gval`,
  `Qval`) -/
  oc : Paper57.Stage3.Lemmas.Onecusp.OnecuspInputs D₀
  /-- the other inputs of `prop:dyadic`, with `lem:dyadic` narrowed ((E), (M)) -/
  restH : DyadicRestH W D₀

/-- **`Narrow.DyadicInputsD W`** (exactly the type of the former field `CorBoundInputs4.dyadicIn`; `Final.lean` now applies `toD` to `dyadicH`)
from `DyadicInputsH W`. -/
noncomputable def DyadicInputsH.toD (I : DyadicInputsH W) : Paper57.Stage3.Narrow.DyadicInputsD W where
  D := toData I.D₀ I.restH.C
  oc := { I.oc with }
  restB := I.restH.toB

end Paper57.Stage3.Final2.DyadicH
