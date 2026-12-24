import Paper57.Stage3.Cert2.FI53Basic

/-!
# Paper 57, Stage 3, track G: the formal immersion at `53` without a full orbit, the cover

From the certificates of all configurations (`hjobs`, proved in `FI53Jobs.lean`) and the reduction
`indep_of_jobOK` (`FI53Basic.lean`): for every `m` of degree `21` on the `26` rational cusps of `X₁(53)_{𝔽₂}`
with a zero in each parity class (no full orbit of `⟨10⟩`), the jets at `∑ m_k c_k` are independent
(`fi53_of`). Steps: if `m ≤ 3` everywhere, the zero configuration covers `m`; otherwise rotate (by the
diamond operator, `phi` = left multiplication by `D`, which maps the jet at `(k, j)` to the jet at
`(k + 1 mod 26, j)`, kernel `rotCheck`) so that a maximal value is at `c₀`, and pad the value at `c₀` to get a
configuration of `confsC` covering the rotated `m` (`mem_tailsC`).
-/

namespace Paper57.Stage3.Cert2.G53

open Paper57.Stage3.Cert

/-! ### The rotation -/

/-- Column `l` of the diamond matrix `D`. -/
def img (l : ℕ) : ℕ := dcol53.getD l 0

/-- `D x` for a bitmask `x` (bits `< 92`). -/
def phi (x : ℕ) : ℕ := xorRange (fun l => if x.testBit l then img l else 0) 92

/-- `D` as a linear map on `𝔽₂^(ℕ)`. -/
noncomputable def phiLin : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun f := ∑ l ∈ Finset.range 92, f l • bv (img l)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem phiLin_bv (x : ℕ) : phiLin (bv x) = bv (phi x) := by
  show ∑ l ∈ Finset.range 92, bv x l • bv (img l) = _
  rw [phi, bv_xorRange]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [bv]
  split_ifs <;> simp [bv_zero, bv]

/-- The rotation of the jets (kernel): `D` maps the jet at `(k, j)` to the jet at `(k + 1 mod 26, j)`. -/
def rotCheck : Bool :=
  (List.range 26).all fun k => (List.range 21).all fun j => phi (vec (k, j)) == vec ((k + 1) % 26, j)

theorem rotCheck_true : rotCheck = true := by decide +kernel

theorem phi_zero : phi 0 = 0 := by
  unfold phi
  have hf : (fun l => if (0 : ℕ).testBit l then img l else 0) = fun _ => 0 := by
    funext l; simp
  rw [hf, xorRange_zero]

theorem phi_vec (k j : ℕ) (hk : k < 26) : phi (vec (k, j)) = vec ((k + 1) % 26, j) := by
  by_cases hj : j < 21
  · have h := rotCheck_true
    simp only [rotCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h k hk j hj
  · rw [(vec_out k j (by omega)).1, (vec_out _ j (by omega)).1, phi_zero]

/-- The rotation of a profile: `(rot p) (k + 1) = p k`. -/
def rot (p : ℕ → ℕ) : ℕ → ℕ := fun k => p ((k + 25) % 26)

/-- **Transport along the rotation**: independence at `rot p` implies independence at `p`. -/
theorem indep_of_rot {p : ℕ → ℕ} (h : Indep (rot p)) : Indep p := by
  let sh : XSet p → XSet (rot p) := fun q => ⟨((q.1.1 + 1) % 26, q.1.2), by
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      have e : ((q.1.1 + 1) % 26 + 25) % 26 = q.1.1 := by have := q.2.1; omega
      simp only [rot, e]; exact q.2.2⟩
  have hinj : Function.Injective sh := by
    intro a b hab
    have h1 := congrArg (fun z : XSet (rot p) => z.1) hab
    simp only [sh, Prod.mk.injEq] at h1
    apply Subtype.ext
    have ha := a.2.1; have hb := b.2.1
    ext
    · omega
    · exact h1.2
  have h2 : LinearIndependent (ZMod 2) (fun q : XSet p => v (sh q).1) := h.comp sh hinj
  have h3 : (fun q : XSet p => v (sh q).1) = phiLin ∘ fun q : XSet p => v q.1 := by
    funext q
    simp only [Function.comp, v, phiLin_bv, sh]
    rw [phi_vec _ _ q.2.1]
  rw [h3] at h2
  exact LinearIndependent.of_comp _ h2

theorem rot_iterate (p : ℕ → ℕ) (t k : ℕ) (hk : k < 26) :
    (rot^[t] p) k = p ((k + 25 * t) % 26) := by
  induction t generalizing p with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [rot]
    congr 1
    omega

theorem indep_of_rot_iterate {p : ℕ → ℕ} (t : ℕ) (h : Indep (rot^[t] p)) : Indep p := by
  induction t generalizing p with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    exact indep_of_rot (ih h)

/-! ### The cover -/

theorem qv_cons (a : ℕ) (tl : List ℕ) (k : ℕ) :
    qv (a :: tl) k = if k = 0 then a else tl.getD (k - 1) 0 := by
  rcases k with _ | k
  · rfl
  · simp [qv]

set_option maxHeartbeats 1000000 in
/-- **The kernel-free part of the formal immersion at `53`**: from certificates of all configurations, the
jets are independent at every `m` of degree `21` with a zero in each parity class. -/
theorem fi53_of (hjobs : ∀ c ∈ confsC, ∃ ents cert, jobOK (decode c) ents cert = true)
    (m : ℕ → ℕ) (hsum : ∑ k ∈ Finset.range 26, m k = 21)
    (he : ∃ k < 26, k % 2 = 0 ∧ m k = 0) (ho : ∃ k < 26, k % 2 = 1 ∧ m k = 0) : Indep m := by
  by_cases hsmall : ∀ k < 26, m k < 4
  · obtain ⟨ents, cert, hj⟩ := hjobs _ List.mem_cons_self
    rw [decode_encode _ (by simp) (by simp)] at hj
    refine indep_of_jobOK hj m hsum he ho ?_ ?_
    · intro k hk hq
      exact absurd (by rw [qv, List.getD_eq_getElem _ _ (by simp; exact hk), List.getElem_replicate]) hq
    · intro k hk h4; have := hsmall k hk; omega
  · push_neg at hsmall
    obtain ⟨k1, hk1, h41⟩ := hsmall
    obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range 26) m
      ⟨k1, Finset.mem_range.mpr hk1⟩
    rw [Finset.mem_range] at hk0
    obtain ⟨t, ht⟩ : ∃ t, t = (26 - k0) % 26 := ⟨_, rfl⟩
    set m' := rot^[t] m with hm'def
    have hm' : ∀ k < 26, m' k = m ((k + 25 * t) % 26) := fun k hk => rot_iterate m t k hk
    have h0 : m' 0 = m k0 := by rw [hm' 0 (by norm_num)]; exact congrArg m (by omega)
    have h40 : 4 ≤ m' 0 := by rw [h0]; exact le_trans h41 (hmax k1 (Finset.mem_range.mpr hk1))
    have hmax' : ∀ k < 26, m' k ≤ m' 0 := by
      intro k hk; rw [hm' k hk, h0]; exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    have hsum' : ∑ k ∈ Finset.range 26, m' k = 21 := by
      rw [Finset.sum_congr rfl (fun k hk => hm' k (Finset.mem_range.mp hk)), ← hsum]
      refine Finset.sum_nbij' (fun k => (k + 25 * t) % 26) (fun k => (k + t) % 26) ?_ ?_ ?_ ?_ ?_
      · intro a _; simp only [Finset.mem_range]; omega
      · intro a _; simp only [Finset.mem_range]; omega
      · intro a ha; simp only [Finset.mem_range] at ha; omega
      · intro a ha; simp only [Finset.mem_range] at ha; omega
      · intro a _; rfl
    -- the zeros of `m'`
    obtain ⟨ke, hke, hke2, hmke⟩ := he
    obtain ⟨ko, hko, hko2, hmko⟩ := ho
    have hz : ∀ k, k < 26 → m k = 0 → m' ((k + t) % 26) = 0 := by
      intro k hk hm
      rw [hm' _ (Nat.mod_lt _ (by norm_num))]
      have : ((k + t) % 26 + 25 * t) % 26 = k := by omega
      rw [this, hm]
    have he' : ∃ k < 26, k % 2 = 0 ∧ m' k = 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with htt | htt
      · exact ⟨(ke + t) % 26, Nat.mod_lt _ (by norm_num), by omega, hz ke hke hmke⟩
      · exact ⟨(ko + t) % 26, Nat.mod_lt _ (by norm_num), by omega, hz ko hko hmko⟩
    have ho' : ∃ k < 26, k % 2 = 1 ∧ m' k = 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with htt | htt
      · exact ⟨(ko + t) % 26, Nat.mod_lt _ (by norm_num), by omega, hz ko hko hmko⟩
      · exact ⟨(ke + t) % 26, Nat.mod_lt _ (by norm_num), by omega, hz ke hke hmke⟩
    -- the configuration
    set f : ℕ → ℕ := fun i => if 4 ≤ m' (i + 1) then m' (i + 1) else 0 with hf
    set tl := (List.range 25).map f with htl
    have htl_sum : tl.sum ≤ 21 - m' 0 := by
      have e1 : ∑ k ∈ Finset.range 26, m' k = (∑ i ∈ Finset.range 25, m' (i + 1)) + m' 0 :=
        Finset.sum_range_succ' _ _
      have e2 : tl.sum = ∑ i ∈ Finset.range 25, f i := by rw [htl, lsum_range]
      have e3 : ∑ i ∈ Finset.range 25, f i ≤ ∑ i ∈ Finset.range 25, m' (i + 1) :=
        Finset.sum_le_sum fun i _ => by simp only [hf]; split_ifs <;> omega
      omega
    have hm0le : m' 0 ≤ 21 := by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (m' i))
        (Finset.mem_range.mpr (show 0 < 26 by norm_num))
      omega
    set a := 21 - tl.sum with ha
    have hget : ∀ i < 25, tl.getD i 0 = f i := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simp [htl]; exact hi)]
      simp [htl]
    have hmem : encode (a :: tl) ∈ confsC := by
      refine List.mem_cons_of_mem _ ?_
      rw [List.mem_flatMap]
      refine ⟨a, List.mem_range'.mpr ⟨a - 4, by omega, by omega⟩, List.mem_map.mpr ⟨encode tl, ?_, rfl⟩⟩
      have := mem_tailsC a tl (21 - a) ?_ (by omega)
      · rwa [show tl.length = 25 by simp [htl]] at this
      · intro x hx
        rw [htl, List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [List.mem_range] at hi
        simp only [hf]
        split_ifs with h4
        · right; exact ⟨h4, le_trans (hmax' (i + 1) (by omega)) (by omega)⟩
        · left; rfl
    obtain ⟨ents, cert, hj⟩ := hjobs _ hmem
    rw [decode_encode _ (by simp [htl]) ?_] at hj
    · refine indep_of_rot_iterate t (indep_of_jobOK hj m' hsum' he' ho' ?_ ?_)
      · intro k hk hq
        rw [qv_cons] at hq
        split_ifs at hq with hk0'
        · subst hk0'; exact h40
        · rw [hget (k - 1) (by omega)] at hq
          simp only [hf] at hq
          split_ifs at hq with h4
          · rwa [show k - 1 + 1 = k by omega] at h4
          · exact absurd rfl hq
      · intro k hk h4
        rw [qv_cons]
        split_ifs with hk0'
        · subst hk0'; omega
        · rw [hget (k - 1) (by omega)]
          have e : f (k - 1) = m' k := by
            simp only [hf]; rw [show k - 1 + 1 = k by omega, if_pos h4]
          rw [e]
    · intro x hx
      rcases List.mem_cons.mp hx with hxa | hx
      · rw [hxa]; omega
      · rw [htl, List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [List.mem_range] at hi
        simp only [hf]
        split_ifs
        · have := hmax' (i + 1) (by omega); omega
        · omega

end Paper57.Stage3.Cert2.G53
