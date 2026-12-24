import Paper57.Stage3.Cert.FICusps97
import Paper57.Stage3.Cert.FI61

/-!
# Paper 57, Stage 3, track C: the `61` entry of `FICusps` (`(d, p) = (21, 61)`)

As `Ident67`/`fiCusps67_of` (`FICusps97.lean`), for `X_H` at `p = 61` (`#H = 2`, `15` rational cusps,
key `21`, the nine maps `κ_n(T_n)(T_q - q - ⟨q⟩)`, `n ∈ {2, 3, 5}`, `q ∈ {3, 5, 7}`, of
`degree21/export_combined_FI.m`), with the kernel theorem `F61.fi61` (`FI61.lean`). `fiCusps_of3`
assembles `FICusps` from the entries at `37` and `43` (still (F)) and the identifications at `61`, `67`,
`97`.
-/

/-! ## The `61` entry (degree `21`) -/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI

/-- The divisor `∑_k m_k c_k` on `(X_H)_{𝔽₂}` at `61`. -/
def ratDivH61 {X : X1Model} {F : F2Model} {FD : FIData X F} (cuspH : Fin 15 → FD.Pt 61 21)
    (m : Fin 15 → ℕ) : Multiset (FD.Pt 61 21) :=
  ∑ k, Multiset.replicate (m k) (cuspH k)

/-- A multiplicity vector on the `15` cusps as a function on `ℕ` (zero from `15` on). -/
def ext15 (m : Fin 15 → ℕ) : ℕ → ℕ := fun k => if h : k < 15 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(21, 61)`** of the explicit data of `Data61.lean` with the objects
of `prop:cusps`, for the labelling `cuspH` of the rational cusps of `X_H` (`#H = 2`, key `21`). -/
structure Ident61 {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 15 → FD.Pt 61 21) :
    Prop where
  /-- (M) `π : X₁(61) → X_H` maps each `𝔽₂`-rational cusp to one of the `c_k = ⟨2⟩^k c₀`, with
  multiplicity one -/
  push_rat : ∀ y : F.Pt 61, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 21) y = {cuspH k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(61)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 61, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M) (category tag corrected after the Stage 3 review of track C: the field carries the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record it replaces) the criterion of `lem:fi` as used by `degree21/export_combined_FI.m`: the jet of order `j`
  at `c_k` is given by the matrices `t ⟨2⟩^k T_(j+1)` modulo `2` of the nine maps `t`, and
  `F61.vec (k, j)` is their image under the fixed linear projection to the four probes; if these are
  independent for `j < m_k` (`F61.Indep`), `f_{t,21}` is a formal immersion at `∑ m_k c_k` -/
  ident : ∀ m : Fin 15 → ℕ, ∑ k, m k = 21 → F61.Indep (ext15 m) →
    FD.FormalImm 61 21 (ratDivH61 cuspH m)

theorem map_eq_sum_replicate15 {β : Type*} (f : Fin 15 → β) (M : Multiset (Fin 15)) :
    M.map f = ∑ k, Multiset.replicate (M.count k) (f k) := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, ih]
    have e : ∀ k, Multiset.replicate ((a ::ₘ M).count k) (f k) =
        Multiset.replicate (M.count k) (f k) + Multiset.replicate (if k = a then 1 else 0) (f k) := by
      intro k; rw [Multiset.count_cons, Multiset.replicate_add]
    have h2 : ∑ k, Multiset.replicate (if k = a then 1 else 0) (f k) = {f a} := by
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, Multiset.replicate_one]
      · intro b _ hb; rw [if_neg hb, Multiset.replicate_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, h2, add_comm,
      Multiset.singleton_add]

theorem sum_ext15 (m : Fin 15 → ℕ) : ∑ k ∈ Finset.range 15, ext15 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext15, k.isLt]

/-- **The `61` entry of `FICusps` from the (M) identification and the kernel certificates.** -/
theorem fiCusps61_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 15 → FD.Pt 61 21}
    (I : Ident61 FD cuspH) :
    ∀ C' : Multiset (F.Pt 61), (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = 21 →
      FD.FormalImm 61 21 (FD.pushFD 21 C') := by
  classical
  intro C' hC hdeg
  let lab : F.Pt 61 → Fin 15 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := 21) y = {cuspH (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 15 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD 21 C' = ratDivH61 cuspH m := by
    have e1 : FD.pushFD 21 C' = (C'.map lab).map cuspH := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate15]
    rfl
  have hsum : ∑ k, m k = 21 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate15 (fun k : Fin 15 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (F61.fi61 _ (by rw [sum_ext15]; exact hsum))

/-- The entries of `cuspTable` at `61`. -/
theorem cuspTable_61 : ∀ r ∈ cuspTable, r.p = 61 → r.key = 21 ∧ r.deg = 21 := by decide

/-- **`FICusps` from the two entries at `37` and `43` (still (F)) and the identifications at
`61`, `67` and `97`.** -/
theorem fiCusps_of3 {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20}
    {cuspH' : Fin 11 → FD.Pt 67 21} {cuspH'' : Fin 15 → FD.Pt 61 21}
    (hother : ∀ r ∈ cuspTable, r.p ≠ 97 → r.p ≠ 67 → r.p ≠ 61 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C'))
    (I : Ident97 FD cuspH) (I' : Ident67 FD cuspH') (I'' : Ident61 FD cuspH'') : FICusps FD := by
  refine fiCusps_of2 (fun r hr hp hp' => ?_) I I'
  by_cases hp'' : r.p = 61
  · obtain ⟨hk, hd⟩ := cuspTable_61 r hr hp''
    obtain ⟨p, key, deg, file, entry⟩ := r
    simp only at hp'' hk hd
    subst hp'' hk hd
    exact fiCusps61_of I''
  · exact hother r hr hp hp' hp''

end Paper57.Stage3.Cert
