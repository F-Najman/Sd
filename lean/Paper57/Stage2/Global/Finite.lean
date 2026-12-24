import Paper57.Stage2.Global.RankZero
import Paper57.Stage2.Global.Characters
import Paper57.Stage2.Global.SubcoverChecks

/-!
# Paper 57, Stage 2 (track C): `lem:finite` for `H` trivial, in its general form

`sections/02_notation.tex`, `lem:finite`: let `α ∈ ℤ[Δ(p)]` be such that `χ(α) = 0` for the
trivial character and for all the strange characters; then `α J₁(p)(ℚ)` is finite. Here `α` is a
finitely supported function `ℕ →₀ ℤ` (coefficients of the diamond operators `⟨a⟩`, `p ∤ a`),
acting on `Pic` by `X1Pic.act`, and `χ(α) = charEval χ α` for mathlib's Dirichlet characters.

The three instances used (Stage 1's `lem_finite`, `lem_finite_H` for `DS75`, and `α = (σ-1)(1+u)`
for `prop:subcover`) are derived from this one statement (`LemFiniteGen`), with the (M) relations
`X1PicDia` (`⟨1⟩ = 1`, `⟨ab⟩ = ⟨a⟩⟨b⟩` on `Pic`) and, for `prop:subcover`, the computation
`χ(σ)^e = -1` for a strange character `χ` of order `2e` and a generator `σ` of `Δ(p)`
(`pow_e_eq_neg_one`).
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2

variable {X : X1Model}

/-- `α = ∑ c_a ⟨a⟩` acting on `Pic p`. -/
noncomputable def X1Pic.act (P : X1Pic X) (p : ℕ) (α : ℕ →₀ ℤ) (c : P.Pic p) : P.Pic p :=
  α.sum fun a n => n • P.diaP p a c

/-- `χ(α) = ∑ c_a χ(a)`. -/
noncomputable def charEval {p : ℕ} (χ : DirichletCharacter ℂ p) (α : ℕ →₀ ℤ) : ℂ :=
  α.sum fun a n => (n : ℂ) * χ (a : ZMod p)

/-- (E) `lem:finite` with `H` trivial (Kato, `[kato, Corollary 14.3]`): if `χ(α) = 0` for the
trivial character and all the strange characters modulo `p`, then `α J₁(p)(ℚ)` is finite. -/
def LemFiniteGen (P : X1Pic X) (IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop) : Prop :=
  ∀ p, p.Prime → 5 ≤ p → ∀ α : ℕ →₀ ℤ, (∀ a ∈ α.support, ¬ p ∣ a) →
    (α.sum fun _ n => n) = 0 → (∀ χ, IsStrange p χ → charEval χ α = 0) →
      (P.act p α '' P.J p).Finite

/-- (M) The diamond operators on `Pic p` form an action of `(ℤ/pℤ)^×`: `⟨1⟩ = 1`,
`⟨ab⟩ = ⟨a⟩⟨b⟩`. -/
structure X1PicDia (P : X1Pic X) : Prop where
  diaP_one : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ c : P.Pic p, P.diaP p 1 c = c
  diaP_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (c : P.Pic p), ¬ p ∣ a → ¬ p ∣ b →
    P.diaP p (a * b) c = P.diaP p a (P.diaP p b c)

theorem act_add (P : X1Pic X) (p : ℕ) (α β : ℕ →₀ ℤ) (c : P.Pic p) :
    P.act p (α + β) c = P.act p α c + P.act p β c :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem act_sub (P : X1Pic X) (p : ℕ) (α β : ℕ →₀ ℤ) (c : P.Pic p) :
    P.act p (α - β) c = P.act p α c - P.act p β c :=
  Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)

theorem act_single (P : X1Pic X) (p : ℕ) (a : ℕ) (n : ℤ) (c : P.Pic p) :
    P.act p (Finsupp.single a n) c = n • P.diaP p a c :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem charEval_add {p : ℕ} (χ : DirichletCharacter ℂ p) (α β : ℕ →₀ ℤ) :
    charEval χ (α + β) = charEval χ α + charEval χ β :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem charEval_sub {p : ℕ} (χ : DirichletCharacter ℂ p) (α β : ℕ →₀ ℤ) :
    charEval χ (α - β) = charEval χ α - charEval χ β :=
  Finsupp.sum_sub_index (fun _ _ _ => by push_cast; ring)

theorem charEval_single {p : ℕ} (χ : DirichletCharacter ℂ p) (a : ℕ) (n : ℤ) :
    charEval χ (Finsupp.single a n) = n * χ (a : ZMod p) :=
  Finsupp.sum_single_index (by simp)

theorem coeffSum_add (α β : ℕ →₀ ℤ) :
    ((α + β).sum fun _ n => n) = (α.sum fun _ n => n) + (β.sum fun _ n => n) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem coeffSum_sub (α β : ℕ →₀ ℤ) :
    ((α - β).sum fun _ n => n) = (α.sum fun _ n => n) - (β.sum fun _ n => n) :=
  Finsupp.sum_sub_index (fun _ _ _ => rfl)

theorem coeffSum_single (a : ℕ) (n : ℤ) : ((Finsupp.single a n).sum fun _ n => n) = n :=
  Finsupp.sum_single_index rfl

theorem act_single_sub (P : X1Pic X) (p : ℕ) (a : ℕ) (c : P.Pic p) :
    P.act p (Finsupp.single a 1 - Finsupp.single 1 1) c = P.diaP p a c - P.diaP p 1 c := by
  unfold X1Pic.act
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), one_smul, one_smul]

theorem support_single_sub (a : ℕ) :
    (Finsupp.single a (1 : ℤ) - Finsupp.single 1 1).support ⊆ {a, 1} := by
  intro b hb
  have := Finsupp.support_sub hb
  rcases Finset.mem_union.mp this with h | h
  · have := Finsupp.support_single_subset h
    simp [Finset.mem_singleton.mp this]
  · have := Finsupp.support_single_subset h
    simp [Finset.mem_singleton.mp this]

/-- `DiamondFinite p a` from `lem:finite` when every strange character is trivial at `a`. -/
theorem diamondFinite_of_gen {P : X1Pic X} (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a)
    (hχ : ∀ χ, IsStrange p χ → χ (a : ZMod p) = 1) : P.DiamondFinite p a := by
  have hfin := hL p hp h5 (Finsupp.single a 1 - Finsupp.single 1 1)
    (fun b hb => by
      rcases Finset.mem_insert.mp (support_single_sub a hb) with rfl | h
      · exact ha
      · rw [Finset.mem_singleton.mp h]
        exact fun h1 => by have := Nat.le_of_dvd one_pos h1; omega)
    (by rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl, sub_self])
    (fun χ hs => by
      unfold charEval
      rw [Finsupp.sum_sub_index (fun _ _ _ => by push_cast; ring), Finsupp.sum_single_index
        (by simp), Finsupp.sum_single_index (by simp), hχ χ hs]
      simp)
  have heq : P.act p (Finsupp.single a 1 - Finsupp.single 1 1) = fun c => P.diaP p a c - c := by
    funext c
    rw [act_single_sub, hD.diaP_one hp h5]
  rw [heq] at hfin
  exact hfin

/-- If `str(p) = 1`, every strange character is trivial (the group they generate is `⊥`). -/
theorem eq_one_of_strOf_eq_one {p : ℕ} {IsStrange : DirichletCharacter ℂ p → Prop}
    (h1 : strOf p IsStrange = 1) {χ : DirichletCharacter ℂ p} (hχ : IsStrange χ) : χ = 1 := by
  have hmem : χ ∈ Subgroup.closure {χ | IsStrange χ} := Subgroup.subset_closure hχ
  have hbot : Subgroup.closure {χ | IsStrange χ} = ⊥ := by
    unfold strOf at h1
    exact Subgroup.eq_bot_of_card_eq _ h1
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hmem

/-! ## The character computation for `α = (σ - 1)(1 + σ^e)` -/

/-- For an even character `χ` of order `2e` and `σ` generating `Δ(p)` (every class is `±σ^k`):
`χ(σ)^e = -1`. -/
theorem pow_e_eq_neg_one {p : ℕ} [hp : Fact p.Prime] {g e : ℕ} (hg : ¬ p ∣ g)
    (hgen : ∀ a < p, 0 < a → ∃ k < p, g ^ k % p = a ∨ (g ^ k + a) % p = 0)
    {χ : DirichletCharacter ℂ p} (hχ : χ.Even) (hord : orderOf χ = 2 * e) (he : 0 < e) :
    χ (g : ZMod p) ^ e = -1 := by
  have hp2 := hp.out.two_le
  have hg0 : (g : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  -- `χ(σ)^{2e} = 1`
  have h2e : (χ (g : ZMod p) ^ e) * (χ (g : ZMod p) ^ e) = 1 := by
    rw [← pow_add, ← two_mul, ← MulChar.pow_apply' χ (by omega), ← hord, pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hg0)]
  rcases mul_self_eq_one_iff.mp h2e with h | h
  · exfalso
    -- then `χ^e = 1`, contradicting `orderOf χ = 2e`
    have hχe : χ ^ e = 1 := by
      ext a
      rw [MulChar.one_apply_coe, MulChar.pow_apply' χ (by omega)]
      set n := (a : ZMod p).val with hn
      have hnpos : 0 < n := by
        rw [hn, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact a.ne_zero
      have hnlt : n < p := ZMod.val_lt _
      have hna : ((n : ℕ) : ZMod p) = a := ZMod.natCast_zmod_val _
      obtain ⟨k, -, hk⟩ := hgen n hnlt hnpos
      have hka : (a : ZMod p) = (g : ZMod p) ^ k ∨ (a : ZMod p) = -((g : ZMod p) ^ k) := by
        rcases hk with hk | hk
        · left; rw [← hna, ← Nat.cast_pow, ← ZMod.natCast_mod (g ^ k) p, hk]
        · right
          have := (add_mod_eq_zero_iff (p := p) (g ^ k) n).mp hk
          rw [← hna, Nat.cast_pow] at *
          rw [this, neg_neg]
      have hval : χ (a : ZMod p) = χ (g : ZMod p) ^ k := by
        rcases hka with h' | h'
        · rw [h', map_pow]
        · rw [h', hχ.eval_neg, map_pow]
      rw [hval, ← pow_mul, mul_comm, pow_mul, h, one_pow]
    have := orderOf_dvd_of_pow_eq_one hχe
    rw [hord] at this
    have := Nat.le_of_dvd he this
    omega
  · exact h

end Paper57.Stage2.Global
