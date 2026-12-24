import Paper57.Stage3.Nonstrange.LinAlg

/-!
# Paper 57, Stage 3 (track E): the linear-complexity certificate of `lem:nonstrange`

The remark after `lem:nonstrange` (`Overleaf manuscript/sections/04_global.tex:148`, manuscript `d0a14d8`):
for a linear functional `λ` on the space, if the sequence `s_i = λ(T^i e')`, `0 ≤ i < 2k`, has linear
complexity `k`, i.e. satisfies no linear recurrence of length less than `k`, then `e', T e', …,
T^{k-1} e'` are linearly independent; the linear complexity is certified by a rational function `φ/ψ`
with `ψ(0) = 1`, `deg ψ ≤ k`, `deg φ < k`, `max(deg ψ, deg φ + 1) = k`, `gcd(φ, ψ) = 1` and
`ψ · ∑ s_i x^i ≡ φ (mod x^{2k})`.

Proved here over any field, with no inputs:

* `HasRec s N m`: `s` satisfies a linear recurrence of length `m` on its first `N` terms
  (`s_i = ∑_{j<m} c_j s_{i-m+j}` for `m ≤ i < N`), and `LinCompGE s N k`: no recurrence of length
  `< k` (linear complexity `≥ k`; this is what a Berlekamp–Massey run returning `L = k` asserts);
* `PadeCert s k φ ψ`: the paper's certificate, with the degrees as `Polynomial.degree`
  (`degree 0 = ⊥`, matching the convention `deg 0 = -1` of the checking scripts
  `degree19..22/verify_large*.py`) and `gcd(φ, ψ) = 1` as `IsCoprime φ ψ` (equivalent over a field);
* `linCompGE_of_padeCert`: the certificate gives linear complexity `≥ k` (uniqueness of the Padé
  approximant: a shorter recurrence `ψ'` would give `ψ' φ = ψ φ'`, so `ψ ∣ ψ'` by coprimality, and
  then `max(deg ψ, deg φ + 1) ≤ max(deg ψ', deg φ' + 1) < k`);
* `linearIndependent_krylov_of_linCompGE`: linear complexity `≥ k` of `λ(T^i e)` on its first `N`
  terms (for any `N`; the paper uses `N = 2k`) gives linear independence of `krylov T e k`;
* `linearIndependent_krylov_of_padeCert`: the composite.
-/

namespace Paper57.Stage3.Nonstrange

open Module Polynomial

section Defs

variable {R : Type*} [CommRing R]

/-- `s` satisfies a linear recurrence of length `m` on its first `N` terms:
`s_i = ∑_{j<m} c_j s_{i-m+j}` for `m ≤ i < N`. -/
def HasRec (s : ℕ → R) (N m : ℕ) : Prop :=
  ∃ c : ℕ → R, ∀ i, m ≤ i → i < N → s i = ∑ j ∈ Finset.range m, c j * s (i - m + j)

/-- The linear complexity of `s_0, …, s_{N-1}` is at least `k`: no linear recurrence of length
`m < k`. -/
def LinCompGE (s : ℕ → R) (N k : ℕ) : Prop := ∀ m < k, ¬ HasRec s N m

/-- `∑_{i<N} s_i x^i`. -/
noncomputable def seqPoly (s : ℕ → R) (N : ℕ) : R[X] := ∑ i ∈ Finset.range N, C (s i) * X ^ i

/-- The paper's certificate of linear complexity `k` for `s_0, …, s_{2k-1}` (remark after
`lem:nonstrange`): `ψ(0) = 1`, `deg ψ ≤ k`, `deg φ < k`, `max(deg ψ, deg φ + 1) = k`,
`gcd(φ, ψ) = 1`, `ψ · ∑_{i<2k} s_i x^i ≡ φ (mod x^{2k})`. -/
structure PadeCert (s : ℕ → R) (k : ℕ) (φ ψ : R[X]) : Prop where
  coeff_zero : ψ.coeff 0 = 1
  deg_psi : ψ.degree ≤ k
  deg_phi : φ.degree < k
  max_eq : max ψ.degree (φ.degree + 1) = k
  coprime : IsCoprime φ ψ
  cong : X ^ (2 * k) ∣ ψ * seqPoly s (2 * k) - φ

theorem coeff_seqPoly (s : ℕ → R) (N b : ℕ) :
    (seqPoly s N).coeff b = if b < N then s b else 0 := by
  simp only [seqPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

end Defs

variable {K : Type*} [Field K]

/-- The reversed connection polynomial `1 - ∑_{j<m} c_j x^{m-j}` of a recurrence. -/
noncomputable def connPoly (c : ℕ → K) (m : ℕ) : K[X] :=
  1 - ∑ j ∈ Finset.range m, C (c j) * X ^ (m - j)

theorem coeff_connPoly (c : ℕ → K) (m a : ℕ) :
    (connPoly c m).coeff a =
      (if a = 0 then 1 else 0) - ∑ j ∈ Finset.range m, if a = m - j then c j else 0 := by
  simp only [connPoly, coeff_sub, coeff_one, finsetSum_coeff, coeff_C_mul_X_pow]

theorem connPoly_coeff_zero (c : ℕ → K) (m : ℕ) : (connPoly c m).coeff 0 = 1 := by
  rw [coeff_connPoly, if_pos rfl]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_neg (by omega)]

theorem connPoly_ne_zero (c : ℕ → K) (m : ℕ) : connPoly c m ≠ 0 := by
  intro h
  have := connPoly_coeff_zero c m
  rw [h, coeff_zero] at this
  exact zero_ne_one this

theorem connPoly_natDegree_le (c : ℕ → K) (m : ℕ) : (connPoly c m).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro a ha
  have ha' : m < a := by exact_mod_cast ha
  rw [coeff_connPoly, if_neg (by omega), Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [if_neg (by omega)]

/-- A recurrence of length `m` gives `ψ' · S ≡ φ' (mod x^N)` with `deg φ' < m`. -/
theorem connPoly_mul_coeff {s : ℕ → K} {N m : ℕ} {c : ℕ → K}
    (hc : ∀ i, m ≤ i → i < N → s i = ∑ j ∈ Finset.range m, c j * s (i - m + j))
    {i : ℕ} (hmi : m ≤ i) (hiN : i < N) : (connPoly c m * seqPoly s N).coeff i = 0 := by
  have hexp : connPoly c m * seqPoly s N =
      seqPoly s N - ∑ j ∈ Finset.range m, C (c j) * (X ^ (m - j) * seqPoly s N) := by
    simp only [connPoly, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [hexp, coeff_sub, finsetSum_coeff, coeff_seqPoly, if_pos hiN, hc i hmi hiN, sub_eq_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_seqPoly, if_pos (by omega)]
  congr 2
  omega

/-- The truncation `∑_{i<m} a_i x^i` of a polynomial. -/
noncomputable def truncBelow (f : K[X]) (m : ℕ) : K[X] := ∑ i ∈ Finset.range m, C (f.coeff i) * X ^ i

theorem coeff_truncBelow (f : K[X]) (m b : ℕ) :
    (truncBelow f m).coeff b = if b < m then f.coeff b else 0 := by
  simp only [truncBelow, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- **The certificate step.** The paper's certificate `φ/ψ` shows that `s_0, …, s_{2k-1}` satisfy no
linear recurrence of length `< k`. -/
theorem linCompGE_of_padeCert {s : ℕ → K} {k : ℕ} {φ ψ : K[X]} (h : PadeCert s k φ ψ) :
    LinCompGE s (2 * k) k := by
  rintro m hm ⟨c, hc⟩
  set N := 2 * k with hN
  set S := seqPoly s N
  set ψ' := connPoly c m with hψ'
  set φ' := truncBelow (ψ' * S) m with hφ'
  -- `ψ' S ≡ φ' (mod x^N)`, `deg φ' < m`
  have hcong' : X ^ N ∣ ψ' * S - φ' := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, coeff_truncBelow]
    split_ifs with hdm
    · exact sub_self _
    · rw [connPoly_mul_coeff hc (by omega) hd, sub_zero]
  have hφ'coeff : ∀ b, m ≤ b → φ'.coeff b = 0 := by
    intro b hb
    rw [coeff_truncBelow, if_neg (by omega)]
  -- `ψ' φ = ψ φ'`
  have hψ0 : ψ ≠ 0 := by
    intro h0
    have := h.coeff_zero
    rw [h0, coeff_zero] at this
    exact zero_ne_one this
  have hψ'0 : ψ' ≠ 0 := connPoly_ne_zero c m
  have hψdeg : ψ.natDegree ≤ k := by
    have := h.deg_psi
    rw [degree_eq_natDegree hψ0] at this
    exact_mod_cast this
  have hφdeg : φ.natDegree < k := by
    by_cases hφ0 : φ = 0
    · rw [hφ0, natDegree_zero]; omega
    · have := h.deg_phi
      rw [degree_eq_natDegree hφ0] at this
      exact_mod_cast this
  have hφ'deg : φ'.natDegree + 1 ≤ m ∨ φ' = 0 := by
    by_cases hφ'0 : φ' = 0
    · exact Or.inr hφ'0
    · left
      by_contra hlt
      have := hφ'coeff φ'.natDegree (by omega)
      exact (leadingCoeff_ne_zero.mpr hφ'0) this
  have hD : ψ' * φ - ψ * φ' = 0 := by
    have hdvd : X ^ N ∣ ψ' * φ - ψ * φ' := by
      have : ψ' * φ - ψ * φ' = ψ * (ψ' * S - φ') - ψ' * (ψ * S - φ) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hcong' _) (dvd_mul_of_dvd_right h.cong _)
    have hdeg : (ψ' * φ - ψ * φ').natDegree < N := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt natDegree_mul_le ?_
        have : ψ'.natDegree ≤ m := connPoly_natDegree_le c m
        omega
      · refine lt_of_le_of_lt natDegree_mul_le ?_
        rcases hφ'deg with h1 | h1
        · omega
        · rw [h1, natDegree_zero]; omega
    ext d
    rw [coeff_zero]
    rcases Nat.lt_or_ge d N with hd | hd
    · exact (X_pow_dvd_iff.mp hdvd) d hd
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hEq : ψ' * φ = ψ * φ' := sub_eq_zero.mp hD
  -- `ψ ∣ ψ'`
  have hdvd : ψ ∣ ψ' := by
    apply h.coprime.symm.dvd_of_dvd_mul_left
    exact ⟨φ', by rw [mul_comm, hEq]⟩
  obtain ⟨w, hw⟩ := hdvd
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact hψ'0 hw
  have hφ'eq : φ' = w * φ := by
    apply mul_left_cancel₀ hψ0
    rw [← hEq, hw]; ring
  have hψle : ψ.natDegree ≤ m := by
    have h1 : ψ.natDegree ≤ ψ'.natDegree := natDegree_le_of_dvd ⟨w, hw⟩ hψ'0
    exact h1.trans (connPoly_natDegree_le c m)
  -- the contradiction with `max(deg ψ, deg φ + 1) = k`
  have hmax := h.max_eq
  have hlt : max ψ.degree (φ.degree + 1) < (k : WithBot ℕ) := by
    apply max_lt
    · rw [degree_eq_natDegree hψ0]; exact_mod_cast (show ψ.natDegree < k by omega)
    · by_cases hφ0 : φ = 0
      · rw [hφ0, degree_zero]; exact WithBot.bot_lt_coe _
      · have hφ'0 : φ' ≠ 0 := by rw [hφ'eq]; exact mul_ne_zero hw0 hφ0
        have h1 : φ.natDegree ≤ φ'.natDegree := by
          rw [hφ'eq, natDegree_mul hw0 hφ0]; omega
        have h2 : φ'.natDegree + 1 ≤ m := hφ'deg.resolve_right hφ'0
        rw [degree_eq_natDegree hφ0]
        exact_mod_cast (show φ.natDegree + 1 < k by omega)
  rw [hmax] at hlt
  exact lt_irrefl _ hlt

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Linear complexity gives independence.** If `λ(T^i e)`, `i < N`, satisfies no linear recurrence
of length `< k`, then `e, T e, …, T^{k-1} e` are linearly independent. -/
theorem linearIndependent_krylov_of_linCompGE {T : Module.End K V} {e : V} (lam : V →ₗ[K] K)
    {N k : ℕ} (h : LinCompGE (fun i => lam ((T ^ i) e)) N k) :
    LinearIndependent K (krylov T e k) := by
  by_contra hli
  obtain ⟨m, hm, c, hc⟩ := exists_rec_of_not_linearIndependent hli
  apply h m hm
  refine ⟨c, fun i hmi _ => ?_⟩
  have hi : (T ^ i) e = (T ^ (i - m)) ((T ^ m) e) := by
    rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hmi]
  simp only
  rw [hi, hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ← mul_apply_eq_comp, ← pow_add]

/-- **The certificate step of `lem:nonstrange`.** A Padé certificate for `λ(T^i e)`, `i < 2k`, gives
linear independence of `e, T e, …, T^{k-1} e`. -/
theorem linearIndependent_krylov_of_padeCert {T : Module.End K V} {e : V} (lam : V →ₗ[K] K)
    {k : ℕ} {φ ψ : K[X]} (h : PadeCert (fun i => lam ((T ^ i) e)) k φ ψ) :
    LinearIndependent K (krylov T e k) :=
  linearIndependent_krylov_of_linCompGE lam (linCompGE_of_padeCert h)

end Paper57.Stage3.Nonstrange
