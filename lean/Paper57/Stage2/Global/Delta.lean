import Paper57.Global

/-!
# Paper 57, Stage 2 (track C): the order of `a` in `Δ(p)`

`Paper57.ordDelta p a` (Stage 1, `Paper57/Global.lean`) is defined by a search: the least
`k ∈ [1, p)` with `a^k ≡ ±1 (mod p)`. Here we prove that it is the order of the class of `a` in
`Δ(p) = (ℤ/pℤ)^×/{±1}` in the sense used by the diamond action: for `p` prime and `p ∤ a`,
`a^k ≡ ±1 (mod p)` if and only if `ordDelta p a ∣ k`, and `ordDelta p a ≥ 1`.
-/

namespace Paper57.Stage2.Global

open Paper57

/-- The test of the search in `ordDelta`. -/
def pmOne (p a k : ℕ) : Bool := a ^ k % p == 1 || a ^ k % p == p - 1

theorem pmOne_iff (p a k : ℕ) : pmOne p a k = true ↔ (a ^ k % p = 1 ∨ a ^ k % p = p - 1) := by
  simp [pmOne]

/-- Specification of `find?` on an interval. -/
theorem find?_range'_spec (P : ℕ → Bool) :
    ∀ (n s k : ℕ), (List.range' s n).find? P = some k →
      P k = true ∧ s ≤ k ∧ ∀ j, s ≤ j → j < k → P j = false := by
  intro n
  induction n with
  | zero => intro s k h; simp at h
  | succ n ih =>
    intro s k h
    rw [List.range'_succ, List.find?_cons] at h
    cases hPs : P s with
    | true =>
      rw [hPs] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hPs, le_refl _, fun j h1 h2 => absurd h2 (by omega)⟩
    | false =>
      rw [hPs] at h
      obtain ⟨h1, h2, h3⟩ := ih (s + 1) k h
      refine ⟨h1, by omega, fun j hj hjk => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hPs
      · exact h3 j (by omega) hjk

/-- In `ZMod p`, `a^k ≡ ±1` is `(a^k)^2 = 1`. -/
theorem pmOne_iff_orderOf (p a k : ℕ) [hp : Fact p.Prime] :
    pmOne p a k = true ↔ orderOf (a : ZMod p) ∣ 2 * k := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [pmOne_iff, orderOf_dvd_iff_pow_eq_one, pow_mul', ← Nat.cast_pow]
  have h1 : (((a ^ k : ℕ) : ZMod p) = 1) ↔ a ^ k % p = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]
  have h2 : (((a ^ k : ℕ) : ZMod p) = -1) ↔ a ^ k % p = p - 1 := by
    have : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  rw [pow_two, mul_self_eq_one_iff, h1, h2]

/-- `ordDelta p a` is positive and is the order of `a` in `Δ(p)`: for `p` prime and `p ∤ a`,
`a^k ≡ ±1 (mod p)` iff `ordDelta p a ∣ k`. -/
theorem ordDelta_spec {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    0 < ordDelta p a ∧ ∀ k, (a ^ k % p = 1 ∨ a ^ k % p = p - 1) ↔ ordDelta p a ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  -- the search succeeds, as `a^(p-1) ≡ 1` (Fermat)
  have hferm : pmOne p a (p - 1) = true := by
    rw [pmOne_iff_orderOf]
    have hu : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    exact Dvd.dvd.mul_left (ZMod.orderOf_dvd_card_sub_one hu) 2
  obtain ⟨o, ho⟩ : ∃ o, (List.range' 1 p).find? (pmOne p a) = some o := by
    rcases h : (List.range' 1 p).find? (pmOne p a) with _ | o
    · rw [List.find?_eq_none] at h
      exact absurd hferm (h (p - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
    · exact ⟨o, rfl⟩
  have hod : ordDelta p a = o := by
    unfold ordDelta
    have : (fun k => a ^ k % p == 1 || a ^ k % p == p - 1) = pmOne p a := rfl
    rw [this, ho]; rfl
  obtain ⟨hPo, ho1, hmin⟩ := find?_range'_spec _ p 1 o ho
  rw [hod]
  refine ⟨ho1, fun k => ?_⟩
  rw [← pmOne_iff, pmOne_iff_orderOf]
  rw [pmOne_iff_orderOf] at hPo
  set N := orderOf (a : ZMod p)
  constructor
  · intro hk
    -- `N ∣ 2 (k % o)`
    have hdecomp : 2 * k = 2 * o * (k / o) + 2 * (k % o) := by
      have := Nat.div_add_mod k o
      rw [mul_assoc, ← mul_add, this]
    have h2 : N ∣ 2 * (k % o) := by
      have h3 : N ∣ 2 * o * (k / o) := Dvd.dvd.mul_right hPo _
      exact (Nat.dvd_add_right h3).mp (hdecomp ▸ hk)
    by_contra hnd
    have hpos : 0 < k % o := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have h4 := hmin (k % o) hpos (Nat.mod_lt _ (by omega))
    have h5 : pmOne p a (k % o) = true := (pmOne_iff_orderOf p a (k % o)).mpr h2
    rw [h4] at h5
    exact Bool.false_ne_true h5
  · rintro ⟨m, rfl⟩
    rw [← mul_assoc]
    exact Dvd.dvd.mul_right hPo m

end Paper57.Stage2.Global

namespace Paper57.Stage2.Global

/-! ## Translating congruences into `ZMod p` -/

theorem mod_eq_one_iff {p : ℕ} (hp2 : 2 ≤ p) (n : ℕ) : n % p = 1 ↔ (n : ZMod p) = 1 := by
  rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]

theorem mod_eq_pred_iff {p : ℕ} (hp2 : 2 ≤ p) (n : ℕ) : n % p = p - 1 ↔ (n : ZMod p) = -1 := by
  have : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : p - 1 < p)]

theorem add_mod_eq_zero_iff {p : ℕ} (a b : ℕ) : (a + b) % p = 0 ↔ (a : ZMod p) = -b := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]

end Paper57.Stage2.Global
