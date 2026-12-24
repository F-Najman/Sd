import Paper57.Stage3.Cert.FICusps61
import Paper57.Stage3.Cert.FIc37

/-!
# Paper 57, Stage 3, track C: the `37` entry of `FICusps` (`(d, p) = (11, 37)`) and the assembly

As `Ident61`/`fiCusps61_of`, for `X₁(37)` (`H` trivial, `18` rational cusps, key `11`,
`t = (T₂ + 2)(T₇ - 7 - ⟨7⟩)` of `audit11/export_FI.m`), with the kernel theorem `F37.fi37c` (`FIc37.lean`).
`fiCusps_of4` assembles `FICusps` from the entry at `43` (in the endpoint: track G's `Cert2.cusps43_of`) and the identifications at `37`,
`61`, `67`, `97`.
-/

/-! ## The `37` entry (degree `11`) -/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI

/-- The divisor `∑_k m_k c_k` on `(X_H)_{𝔽₂}` at `37`. -/
def ratDivH37 {X : X1Model} {F : F2Model} {FD : FIData X F} (cuspH : Fin 18 → FD.Pt 37 11)
    (m : Fin 18 → ℕ) : Multiset (FD.Pt 37 11) :=
  ∑ k, Multiset.replicate (m k) (cuspH k)

/-- A multiplicity vector on the `18` cusps as a function on `ℕ` (zero from `18` on). -/
def ext18 (m : Fin 18 → ℕ) : ℕ → ℕ := fun k => if h : k < 18 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(11, 37)`** of the explicit data of `Data37c.lean` with the objects
of `prop:cusps`, for the labelling `cuspH` of the rational cusps of `X_H` (`H` trivial, `X_H = X₁(37)`, key `11`). -/
structure Ident37c {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 18 → FD.Pt 37 11) :
    Prop where
  /-- (M) `π : X₁(37) → X_H` maps each `𝔽₂`-rational cusp to one of the `c_k = ⟨2⟩^k c₀` (here `π` is the identity of `X₁(37)`), with
  multiplicity one -/
  push_rat : ∀ y : F.Pt 37, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 11) y = {cuspH k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(37)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 37, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M) (category tag corrected after the Stage 3 review of track C: the field carries the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record it replaces) the criterion of `lem:fi` as used by `audit11/export_FI.m`: the jet of order `j` at `c_k` is
  given by the matrix `t ⟨2⟩^k T_(j+1)` modulo `2` (`F37.vec (k, j)`), `t = (T₂ + 2)(T₇ - 7 - ⟨7⟩)`; if
  these are independent for `j < m_k` (`F37.Indep`), `f_{t,11}` is a formal immersion at `∑ m_k c_k` -/
  ident : ∀ m : Fin 18 → ℕ, ∑ k, m k = 11 → F37.Indep (ext18 m) →
    FD.FormalImm 37 11 (ratDivH37 cuspH m)

theorem map_eq_sum_replicate18 {β : Type*} (f : Fin 18 → β) (M : Multiset (Fin 18)) :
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

theorem sum_ext18 (m : Fin 18 → ℕ) : ∑ k ∈ Finset.range 18, ext18 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext18, k.isLt]

/-- **The `37` entry of `FICusps` from the (M) identification and the kernel certificates.** -/
theorem fiCusps37_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 18 → FD.Pt 37 11}
    (I : Ident37c FD cuspH) :
    ∀ C' : Multiset (F.Pt 37), (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = 11 →
      FD.FormalImm 37 11 (FD.pushFD 11 C') := by
  classical
  intro C' hC hdeg
  let lab : F.Pt 37 → Fin 18 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := 11) y = {cuspH (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 18 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD 11 C' = ratDivH37 cuspH m := by
    have e1 : FD.pushFD 11 C' = (C'.map lab).map cuspH := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate18]
    rfl
  have hsum : ∑ k, m k = 11 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate18 (fun k : Fin 18 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (F37.fi37c _ (by rw [sum_ext18]; exact hsum))

/-- The entries of `cuspTable` at `37`. -/
theorem cuspTable_37 : ∀ r ∈ cuspTable, r.p = 37 → r.key = 11 ∧ r.deg = 11 := by decide

/-- The primes of `cuspTable`. -/
theorem cuspTable_primes : ∀ r ∈ cuspTable, r.p = 37 ∨ r.p = 43 ∨ r.p = 61 ∨ r.p = 67 ∨ r.p = 97 := by
  decide

/-- **`FICusps` from the entry at `43` (track G's `Cert2.cusps43_of` in the endpoint) and the identifications at `37`, `61`, `67`, `97`.** -/
theorem fiCusps_of4 {X : X1Model} {F : F2Model} {FD : FIData X F} {cH97 : Fin 8 → FD.Pt 97 20}
    {cH67 : Fin 11 → FD.Pt 67 21} {cH61 : Fin 15 → FD.Pt 61 21} {cH37 : Fin 18 → FD.Pt 37 11}
    (h43 : ∀ r ∈ cuspTable, r.p = 43 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C'))
    (I97 : Ident97 FD cH97) (I67 : Ident67 FD cH67) (I61 : Ident61 FD cH61)
    (I37 : Ident37c FD cH37) : FICusps FD := by
  refine fiCusps_of3 (fun r hr hp hp' hp'' => ?_) I97 I67 I61
  by_cases h37 : r.p = 37
  · obtain ⟨hk, hd⟩ := cuspTable_37 r hr h37
    obtain ⟨p, key, deg, file, entry⟩ := r
    simp only at h37 hk hd
    subst h37 hk hd
    exact fiCusps37_of I37
  · have h43' : r.p = 43 := by
      have := cuspTable_primes r hr
      omega
    exact h43 r hr h43'

end Paper57.Stage3.Cert
