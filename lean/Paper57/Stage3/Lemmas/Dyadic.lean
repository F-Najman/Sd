import Mathlib
import Paper57.Stage2.Bound.Admissible

/-!
# Paper 57, Stage 3, track B: `prop:dyadic` for `ℓ = 2`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, `prop:dyadic` (with `lem:onecusp`
and `lem:dyadic`), case `ℓ = 2`, `m = 2d`:

> Suppose the opposite. By `lem:onecusp`, after applying the Atkin-Lehner involution if necessary,
> there is a non-cuspidal effective divisor `D₀` of degree `d` on `X₀(p)`, defined over `ℚ`, with
> `D̄₀ = d∞`. For `k ≥ 1` let `f_k : X₀(p)^{(k)} → A`, `D ↦ π[D - k∞]`. The point `f_d(D₀) ∈ A(ℚ)` is
> torsion and it reduces to `f_d(d∞) = 0`. […] Suppose now that `ℓ = 2`, so `m = 2d`. Then
> `2f_d(D₀) = f_m(2D₀) = 0` by `lem:torsion` a). As `D̄₀ = d∞`, the polynomial
> `E_{D₀}(t) = ∏_j (1 - q_j t)` […] has coefficients in `ℤ₂` and is congruent to `1` modulo `2`. Hence
> `E_{2D₀}(t) = E_{D₀}(t)² ≡ 1 (mod 4)`, i.e. all the coordinates `s_i(2D₀)` are in `4ℤ₂`, and as
> `D₀ ≠ d∞`, not all of them are `0`. Let `k ≥ 2` be the minimum of their valuations, attained at
> `s_i`, and let `g_i` be as in `lem:dyadic`. Then `2s_i(2D₀)` has valuation `k + 1`, while
> `Q_i(s(2D₀))` has valuation at least `2k > k + 1`. Hence `g_i(f_m(2D₀)) ≠ 0`, which contradicts
> `f_m(2D₀) = 0`.

This module proves the Stage 2 field `CorBoundInputs.dyadic` (`Stage2/Bound/CorBound.lean`, (O)),
for any predicate `WindIndep`, from `DyadicInputs WindIndep` (theorem `dyadic_of`). Proved here, with
mathlib's `ℤ₂ = PadicInt 2`: the torsion step (`A(ℚ)` finite, the kernel of reduction on torsion is
killed by `2`, so `f_m(2D₀) = 2 f_d(D₀) = 0`), the congruence `E_{D₀}² ≡ 1 (mod 4)` (so
`‖s_i(2D₀)‖ ≤ 1/4`), and the final `2`-adic estimate (in norms: `‖2s_i‖ = M/2 > M² ≥ ‖Q_i(s)‖`
for `M = max_j ‖s_j‖ ∈ (0, 1/4]`, so `g_i(f_m(2D₀)) = 2s_i + Q_i(s) ≠ 0`). Inputs: (O) `lem:onecusp`
(with the moduli interpretation of the trace divisor), (O) `lem:dyadic`, (E) `A(ℚ)` finite
(`[DKSS, Theorem 2.2]`) and `lem:torsion` a) for `ℓ = 2` (`[parent, Lemme 1.7]`), and (M) facts
about the formal coordinates `s_i` at `k∞` and the maps `f_k`.
-/

namespace Paper57.Stage3.Lemmas.Dyadic

open Paper57 Paper57.Stage2.Bound Polynomial

/-- Data for `prop:dyadic` with `ℓ = 2`, at each prime `p`: effective divisors over `ℚ` on `X₀(p)`
reducing to `k∞` modulo `2` (after `w_p`), the winding quotient `A(ℚ)` with its reduction, the maps
`f_k`, the polynomials `E_D(t) = ∏(1 - q_j t) ∈ ℤ₂[t]`, the formal coordinates `s_i(D)`, and the values
`g_i(f_k(D))` and `Q_i(s(D))` of the functions of `lem:dyadic`. -/
structure DyadicData : Type 1 where
  /-- effective divisors of degree `k` on `X₀(p)` over `ℚ` with reduction `k∞` modulo `2` -/
  Eff : ℕ → ℕ → Type
  /-- `k∞` -/
  inf : (p k : ℕ) → Eff p k
  /-- `D ↦ 2D` -/
  dbl : {p k : ℕ} → Eff p k → Eff p (2 * k)
  /-- `A(ℚ)` for the winding quotient `A = J₀(p)/I J₀(p)` -/
  A : ℕ → Type
  [grpA : ∀ p, AddCommGroup (A p)]
  /-- `A(𝔽₂)` (the special fibre of the Néron model) -/
  AF : ℕ → Type
  [grpAF : ∀ p, AddCommGroup (AF p)]
  /-- reduction modulo `2` on `A(ℚ)` -/
  redA : (p : ℕ) → A p →+ AF p
  /-- `f_k(D) = π[D - k∞]` -/
  fmap : {p k : ℕ} → Eff p k → A p
  /-- `E_D(t) = ∏_j (1 - q_j t)`, `q_j` the values of the `q`-parameter at `∞` at the points of `D` -/
  ED : {p k : ℕ} → Eff p k → ℤ_[2][X]
  /-- the formal coordinates `s_i(D)` at `k∞` (the elementary symmetric functions of the `q_j`) -/
  s : {p k : ℕ} → Eff p k → ℕ → ℤ_[2]
  /-- `g_i(f_k(D))`, `g_i` the formal functions of `lem:dyadic` on `A_{ℤ₂}` at `0` -/
  gval : {p k : ℕ} → Eff p k → ℕ → ℤ_[2]
  /-- `Q_i(s(D))`, `Q_i ∈ (s_1, …, s_k)²` as in `lem:dyadic` -/
  Qval : {p k : ℕ} → Eff p k → ℕ → ℤ_[2]

attribute [instance] DyadicData.grpA DyadicData.grpAF

/-- The inputs of `prop:dyadic` (`ℓ = 2`) other than `lem:onecusp`, for a predicate `W = WindIndep`
(`W p m`: `T₁e, …, T_m e` are linearly independent in `𝕋e/2𝕋e`) and data `D`. Categories: (E)
external theorem, (O) original theory of the paper, (M) model comparison. -/
structure DyadicRest (W : ℕ → ℕ → Prop) (D : DyadicData) : Prop where
  /-- (E) `A(ℚ)` is finite (`[DKSS, Theorem 2.2]`) -/
  A_finite : ∀ p : ℕ, p.Prime → p ≠ 2 → Finite (D.A p)
  /-- (E) `lem:torsion` a) for `ℓ = 2` (`[parent, Lemme 1.7]`, applied to the Néron model of `A` over
  `ℤ_{(2)}`; `A` has good reduction at `2`): the kernel of reduction on `A(ℚ)_tors` is killed by `2` -/
  ker_two : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : D.A p, IsOfFinAddOrder a → D.redA p a = 0 → 2 • a = 0
  /-- (M) `f_k(D)` reduces to `f_k(k∞) = 0` (reduction commutes with `f_k`, and `D̄ = k∞`) -/
  red_f : ∀ {p k : ℕ} (E : D.Eff p k), D.redA p (D.fmap E) = 0
  /-- (M) `f_{2k}(2D) = 2 f_k(D)` (`f_k(D) = π[D - k∞]` is additive) -/
  f_dbl : ∀ {p k : ℕ} (E : D.Eff p k), D.fmap (D.dbl E) = 2 • D.fmap E
  /-- (M) `D̄ = k∞`: the `q_j` lie in the maximal ideal, and `E_D` has coefficients in `ℤ₂` (`D` is
  defined over `ℚ`), so `E_D ≡ 1 (mod 2)` -/
  ED_mod2 : ∀ {p k : ℕ} (E : D.Eff p k), ∃ F : ℤ_[2][X], D.ED E = 1 + C 2 * F
  /-- (M) `E_{2D} = E_D²` -/
  ED_dbl : ∀ {p k : ℕ} (E : D.Eff p k), D.ED (D.dbl E) = D.ED E ^ 2
  /-- (M) `s_i(D)` is the `i`-th elementary symmetric function of the `q_j`, i.e. `(-1)^i` times the
  coefficient of `t^i` in `E_D(t)` -/
  s_coeff : ∀ {p k : ℕ} (E : D.Eff p k) (i : ℕ), D.s E i = (-1) ^ i * (D.ED E).coeff i
  /-- (M) the `s_i`, `1 ≤ i ≤ k`, are formal coordinates on `X₀(p)^{(k)}_{ℤ₂}` at `k∞`: they all
  vanish only at `k∞` -/
  s_ne : ∀ {p k : ℕ} (E : D.Eff p k), E ≠ D.inf p k → ∃ i, 1 ≤ i ∧ i ≤ k ∧ D.s E i ≠ 0
  /-- (O) `lem:dyadic`: if `T₁e, …, T_m e` are linearly independent in `𝕋e/2𝕋e`, there are formal
  functions `g_1, …, g_m` on `A_{ℤ₂}` at `0`, vanishing at `0`, with `f_m^* g_i = 2 s_i + Q_i(s)` and
  `Q_i ∈ (s_1, …, s_m)²` (so `‖Q_i(s)‖ ≤ (max_j ‖s_j‖)²`, the `Q_i` having coefficients in `ℤ₂`) -/
  dyadic_lemma : ∀ p m : ℕ, p.Prime → p ≠ 2 → W p m → ∀ (E : D.Eff p m) (i : ℕ), 1 ≤ i → i ≤ m →
    (D.fmap E = 0 → D.gval E i = 0) ∧ D.gval E i = 2 * D.s E i + D.Qval E i ∧
      ∀ c : ℝ, (∀ j, 1 ≤ j → j ≤ m → ‖D.s E j‖ ≤ c) → ‖D.Qval E i‖ ≤ c ^ 2

/-- The narrower inputs of `prop:dyadic` (`ℓ = 2`): the data, `lem:onecusp` and `DyadicRest`. -/
structure DyadicInputs (W : ℕ → ℕ → Prop) : Type 1 where
  /-- the data -/
  D : DyadicData
  /-- (O) `lem:onecusp` (`ℓ = 2`), applied to the trace divisor `D₀` of `(E, ⟨P⟩) ∈ X₀(p)(K)` for a
  point of order `p` over a number field of degree `d` (after `w_p` if necessary): if `p ∈ S(d)` is
  not `2`-admissible for `d`, there is `D₀ ∈ Eff p d`, and `2D₀ ≠ 2d∞` as `D₀` has no cusps in its
  support -/
  onecusp : ∀ d p : ℕ, 1 ≤ d → p.Prime → p ≠ 2 → p ∈ S d → ¬ Admissible2 d p →
    ∃ D₀ : D.Eff p d, D.dbl D₀ ≠ D.inf p (2 * d)
  /-- the other inputs ((E), (O) `lem:dyadic`, (M)), see `DyadicRest` -/
  rest : DyadicRest W D

/-! ## The `2`-adic estimates (genuine) -/

theorem norm_two : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
  have := PadicInt.norm_p (p := 2)
  push_cast at this
  rw [this]; norm_num

theorem norm_four : ‖(4 : ℤ_[2])‖ = 1 / 4 := by
  rw [show (4 : ℤ_[2]) = 2 * 2 by norm_num, norm_mul, norm_two]; norm_num

/-- `E ≡ 1 (mod 2)` implies `E² ≡ 1 (mod 4)`: the coefficients of `t^i`, `i ≥ 1`, of `E²` have norm
`≤ 1/4`. -/
theorem coeff_sq_le {E F : ℤ_[2][X]} (hE : E = 1 + C 2 * F) {i : ℕ} (hi : 1 ≤ i) :
    ‖(E ^ 2).coeff i‖ ≤ 1 / 4 := by
  have h : E ^ 2 = 1 + C 4 * (F + F ^ 2) := by
    rw [hE, show (C 4 : ℤ_[2][X]) = 4 from map_ofNat C 4, show (C 2 : ℤ_[2][X]) = 2 from map_ofNat C 2]
    ring
  have h1 : (1 : ℤ_[2][X]).coeff i = 0 := by
    rw [coeff_one]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  rw [h, coeff_add, coeff_C_mul, h1, zero_add, norm_mul, norm_four]
  have := PadicInt.norm_le_one ((F + F ^ 2).coeff i)
  linarith

/-- The final estimate: if `x = 2s + Q` with `0 < ‖s‖ = M ≤ 1/4` and `‖Q‖ ≤ M²`, then `x ≠ 0`. -/
theorem ne_zero_of_est {s Q : ℤ_[2]} {M : ℝ} (hM : ‖s‖ = M) (hM0 : 0 < M) (hM4 : M ≤ 1 / 4)
    (hQ : ‖Q‖ ≤ M ^ 2) : 2 * s + Q ≠ 0 := by
  have h2s : ‖2 * s‖ = M / 2 := by rw [norm_mul, norm_two, hM]; ring
  have hlt : ‖Q‖ < ‖2 * s‖ := by rw [h2s]; nlinarith
  have hne : ‖2 * s‖ ≠ ‖Q‖ := ne_of_gt hlt
  intro h0
  have := PadicInt.norm_add_eq_max_of_ne hne
  rw [h0, norm_zero, max_eq_left hlt.le, h2s] at this
  linarith

/-! ## `prop:dyadic` -/

/-- **The Stage 2 field `CorBoundInputs.dyadic`** (`prop:dyadic` for `ℓ = 2`, `m = 2d`). -/
theorem dyadic_of {W : ℕ → ℕ → Prop} (I : DyadicInputs W) :
    ∀ d p : ℕ, 1 ≤ d → p.Prime → p ≠ 2 → W p (2 * d) → p ∈ S d → Admissible2 d p := by
  intro d p hd hp hp2 hW hS
  by_contra hadm
  obtain ⟨D₀, hne⟩ := I.onecusp d p hd hp hp2 hS hadm
  set E := I.D.dbl D₀ with hEdef
  -- `f_m(2D₀) = 2 f_d(D₀) = 0`
  have hf0 : I.D.fmap E = 0 := by
    have := I.rest.A_finite p hp hp2
    rw [hEdef, I.rest.f_dbl]
    exact I.rest.ker_two p hp hp2 _ (isOfFinAddOrder_of_finite _) (I.rest.red_f D₀)
  -- `‖s_i(2D₀)‖ ≤ 1/4` for `i ≥ 1`
  obtain ⟨F, hF⟩ := I.rest.ED_mod2 D₀
  have hs4 : ∀ j, 1 ≤ j → ‖I.D.s E j‖ ≤ 1 / 4 := by
    intro j hj
    rw [I.rest.s_coeff, hEdef, I.rest.ED_dbl, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact coeff_sq_le hF hj
  -- the index `i` of maximal norm (minimal valuation)
  obtain ⟨i0, hi0, hi0m, hs0⟩ := I.rest.s_ne E hne
  obtain ⟨i, hi, hmax⟩ := (Finset.Icc 1 (2 * d)).exists_max_image (fun j => ‖I.D.s E j‖)
    ⟨i0, Finset.mem_Icc.mpr ⟨hi0, hi0m⟩⟩
  rw [Finset.mem_Icc] at hi
  have hM0 : 0 < ‖I.D.s E i‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hs0) (hmax i0 (Finset.mem_Icc.mpr ⟨hi0, hi0m⟩))
  obtain ⟨hg0, hgeq, hQ⟩ := I.rest.dyadic_lemma p (2 * d) hp hp2 hW E i hi.1 hi.2
  have hQ' := hQ ‖I.D.s E i‖ (fun j hj1 hj2 => hmax j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩))
  have := ne_zero_of_est rfl hM0 (hs4 i hi.1) hQ'
  rw [← hgeq] at this
  exact this (hg0 hf0)

end Paper57.Stage3.Lemmas.Dyadic
