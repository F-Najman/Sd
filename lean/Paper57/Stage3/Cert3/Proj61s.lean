import Paper57.Stage3.Cert3.FI61sBasic
import Paper57.Stage3.Cert3.Data61sFull

/-!
# Paper 57, Stage 3, track I: from the restricted jets to the full jets at `(22, 61)`

`FI61sBasic.lean` works with the jets restricted to the `120` rows `sel`. Here the restriction is proved:
`res` (the linear map `f ↦ (t ↦ f (sel t))` for `t < 120`) maps the full jet `bv (fvec q)` (all `1512`
rows of `degree22/full_cusps61_sharp_data.m`, `Data61sFull.lean`) to `bv (vec q)` (`projCheck`, kernel),
so independence of the restricted jets implies independence of the full jets (`indepFull_of_indep`).
-/

namespace Paper57.Stage3.Cert3.I61

open Paper57.Stage3.Cert

/-- The full jet (all `1512` rows, a bitmask) at a position. -/
def fvec (q : ℕ × ℕ) : ℕ :=
  if q.1 < 30 ∧ q.2 < 22 then (FT >>> (1512 * (22 * q.1 + q.2))) % 2 ^ 1512 else 0

/-- The `t`-th selected row. -/
def sel (t : ℕ) : ℕ := (SELT >>> (11 * t)) % 2 ^ 11

/-- **The criterion with the full jets**: the columns of `RelativeCuspJets` at the positions of
`∑ m_k c_k` are independent. -/
def IndepFull (m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) (fun q => bv (fvec q)) (XSet m)

/-- The restricted jets are the restrictions of the full jets to the rows `sel` (kernel). -/
def projCheck : Bool :=
  (List.range 30).all fun k => (List.range 22).all fun j =>
    decide (vec (k, j) < 2 ^ 120) &&
      (List.range 120).all fun t => (vec (k, j)).testBit t == (fvec (k, j)).testBit (sel t)

theorem projCheck_true : projCheck = true := by decide +kernel

/-- The restriction to the rows `sel`. -/
noncomputable def res : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun f := fun t => if t < 120 then f (sel t) else 0
  map_add' f g := by
    funext t; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem res_bv (q : ℕ × ℕ) (hq : q.1 < 30) : res (bv (fvec q)) = bv (vec q) := by
  obtain ⟨k, j⟩ := q
  by_cases hj : j < 22
  · have h := projCheck_true
    simp only [projCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨hlt, hbits⟩ := h k hq j hj
    funext t
    show (if t < 120 then bv (fvec (k, j)) (sel t) else 0) = bv (vec (k, j)) t
    split_ifs with ht
    · rw [bv_apply, bv_apply, hbits t ht]
    · rw [bv_apply, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl
  · have h1 : fvec (k, j) = 0 := by simp only [fvec]; rw [if_neg (by omega)]
    have h2 : vec (k, j) = 0 := by simp only [vec]; rw [if_neg (by omega)]
    rw [h1, h2, bv_zero, map_zero]

/-- **Independence of the restricted jets implies independence of the full jets.** -/
theorem indepFull_of_indep {m : ℕ → ℕ} (h : Indep m) : IndepFull m := by
  refine LinearIndepOn.of_comp res (h.congr fun q hq => ?_)
  simp only [Function.comp, v]
  exact (res_bv q hq.1).symm

end Paper57.Stage3.Cert3.I61
