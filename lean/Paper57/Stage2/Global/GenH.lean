import Paper57.Stage2.Global.Characters
import Paper57.Stage2.Global.Delta

/-!
# Paper 57, Stage 2 (track C): a generator of `H`, the subgroup where the strange characters vanish

For a set `S` of even characters modulo a prime `p` generating a group of order `s = strOf p S`,
and a primitive root `r` modulo `p`, the class of `gHdef p S = r^s` generates the subgroup `H` of
`Δ(p)` of order `(p-1)/(2s)` (the unique one), and every `χ ∈ S` is trivial at `r^s`:

* `gHdef_ndvd`: `p ∤ r^s`;
* `gHdef_ord`: `ordDelta p (r^s) = (p-1)/(2s)`;
* `gHdef_ker`: `χ(r^s) = 1` for `χ ∈ S`.
-/

namespace Paper57.Stage2.Global

/-- A primitive root modulo `p` (as a natural number in `[1, p)`), `1` if `p` is not prime. -/
noncomputable def primRoot (p : ℕ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    ((Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ)) : (ZMod p)ˣ) : ZMod p).val
  else 1

/-- `r^{str}`, a generator of `H`. -/
noncomputable def gHdef (p : ℕ) (S : DirichletCharacter ℂ p → Prop) : ℕ :=
  primRoot p ^ strOf p S

variable {p : ℕ} [hp : Fact p.Prime]

theorem primRoot_spec : ∃ u : (ZMod p)ˣ, (∀ x, x ∈ Subgroup.zpowers u) ∧
    ((primRoot p : ℕ) : ZMod p) = u := by
  refine ⟨Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ)),
    Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ)), ?_⟩
  unfold primRoot
  split_ifs with h
  · exact ZMod.natCast_zmod_val _
  · exact absurd hp.out h

theorem orderOf_primRoot : orderOf ((primRoot p : ℕ) : ZMod p) = p - 1 := by
  obtain ⟨u, hu, hr⟩ := primRoot_spec (p := p)
  rw [hr, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
    ZMod.card_units]

theorem primRoot_ndvd : ¬ p ∣ primRoot p := by
  obtain ⟨u, -, hr⟩ := primRoot_spec (p := p)
  rw [← ZMod.natCast_eq_zero_iff, hr]
  exact u.ne_zero

theorem gHdef_ndvd (S : DirichletCharacter ℂ p → Prop) : ¬ p ∣ gHdef p S :=
  fun h => primRoot_ndvd (hp.out.dvd_of_dvd_pow h)

/-- `ordDelta p (r^s) = (p-1)/(2s)` for a set `S` of even characters, `p` odd. -/
theorem gHdef_ord (hp2 : p ≠ 2) (S : DirichletCharacter ℂ p → Prop)
    (hS : ∀ χ, S χ → χ.Even) : ordDelta p (gHdef p S) = (p - 1) / (2 * strOf p S) := by
  have h2s := two_strOf_dvd hp2 S hS
  have hspos : 0 < strOf p S := by unfold strOf; exact Nat.card_pos
  obtain ⟨s, hs⟩ : ∃ s, s = strOf p S := ⟨_, rfl⟩
  rw [← hs] at h2s hspos ⊢
  have hodd : 2 ∣ p - 1 := by
    rcases hp.out.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (p - 1) / 2 := ⟨_, rfl⟩
  have hpN : p - 1 = 2 * N := by rw [hN]; exact (Nat.mul_div_cancel' hodd).symm
  obtain ⟨m, hm⟩ : s ∣ N := by
    obtain ⟨m, hm⟩ := h2s
    exact ⟨m, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [← hpN, hm, mul_assoc])⟩
  have htarget : (p - 1) / (2 * s) = m := by
    rw [hpN, hm, ← mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  rw [htarget]
  obtain ⟨-, hspec⟩ := ordDelta_spec hp.out (gHdef_ndvd S)
  -- `(r^s)^k ≡ ±1 ↔ m ∣ k`
  have key : ∀ k, (gHdef p S ^ k % p = 1 ∨ gHdef p S ^ k % p = p - 1) ↔ m ∣ k := by
    intro k
    rw [gHdef, ← hs, ← pow_mul, ← pmOne_iff, pmOne_iff_orderOf, orderOf_primRoot, hpN, hm]
    constructor
    · intro h
      have h1 : 2 * (s * m) ∣ 2 * (s * k) := by
        rwa [show 2 * (s * k) = 2 * (s * k) from rfl] at h
      exact Nat.dvd_of_mul_dvd_mul_left hspos (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1)
    · rintro ⟨n, rfl⟩
      exact ⟨n, by ring⟩
  apply Nat.dvd_antisymm
  · exact (hspec _).mp ((key _).mpr dvd_rfl)
  · exact (key _).mp ((hspec _).mpr dvd_rfl)

/-- Every character in `S` is trivial at `r^s`. -/
theorem gHdef_ker (S : DirichletCharacter ℂ p → Prop) {χ : DirichletCharacter ℂ p} (hχ : S χ) :
    χ (gHdef p S : ZMod p) = 1 := by
  have hmem : χ ∈ Subgroup.closure {χ | S χ} := Subgroup.subset_closure hχ
  have hdvd : orderOf χ ∣ strOf p S := by
    rw [← Subgroup.orderOf_mk χ hmem]
    exact orderOf_dvd_natCard _
  have hpow : χ ^ strOf p S = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hr0 : IsUnit ((primRoot p : ℕ) : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact primRoot_ndvd
  rw [gHdef, Nat.cast_pow, map_pow]
  rcases Nat.eq_zero_or_pos (strOf p S) with h0 | hpos
  · rw [h0, pow_zero]
  · rw [← MulChar.pow_apply' χ hpos.ne', hpow, MulChar.one_apply hr0]

end Paper57.Stage2.Global
