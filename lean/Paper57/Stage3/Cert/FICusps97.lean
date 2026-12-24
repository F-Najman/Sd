import Paper57.Stage3.Cert.FI97
import Paper57.Stage3.Cert.FI67
import Paper57.Stage2.FI.Core

/-!
# Paper 57, Stage 3, track C: the `97` entry of `FICusps` from an (M) identification and kernel certificates

Stage 2's (F) record `Paper57.Stage2.FI.FICusps FD` (`FIInputs.cusps`) asserts, for each of the five
entries of `cuspTable`, that `f_{t,deg}` on `X_H` is a formal immersion at every sum of rational cusps of
degree `deg`. For the entry `(p, key, deg) = (97, 20, 20)` (`degree20/check_fi.log` line 4) this is proved
here (`fiCusps97_of`) from

* the (M) identification `Ident97 FD cuspH` below: a labelling `cuspH : Fin 8 → FD.Pt 97 20` of the
  `8` rational cusps `c_k = ⟨5⟩^k c₀` of `(X_H)_{𝔽₂}`, the images of the rational cusps of
  `X₁(97)_{𝔽₂}`, and the criterion of `lem:fi` in the form used by `degree20/export_FI_fast.m`
  (independence of the matrices `t ⟨5⟩^k T_(j+1)`, `j < m_k`, modulo `2`, implies that `f_{t,∑m}` is a
  formal immersion at `∑ m_k c_k`);
* the kernel theorem `F97.fi97` (`FI97.lean`).

`fiCusps_of` then gives the whole `FICusps FD` from the four other entries (still (F)) and `Ident97`.
-/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI

/-- The divisor `∑_k m_k c_k` on `(X_H)_{𝔽₂}`. -/
def ratDivH {X : X1Model} {F : F2Model} {FD : FIData X F} (cuspH : Fin 8 → FD.Pt 97 20)
    (m : Fin 8 → ℕ) : Multiset (FD.Pt 97 20) :=
  ∑ k, Multiset.replicate (m k) (cuspH k)

/-- A multiplicity vector on the `8` cusps as a function on `ℕ` (zero from `8` on). -/
def ext8 (m : Fin 8 → ℕ) : ℕ → ℕ := fun k => if h : k < 8 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(20, 97)`** of the explicit data of `Data97.lean` with the objects
of `prop:cusps`, for the labelling `cuspH` of the rational cusps of `X_H` (`#H = 6`, key `20`). -/
structure Ident97 {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 8 → FD.Pt 97 20) :
    Prop where
  /-- (M) `π : X₁(97) → X_H` maps each `𝔽₂`-rational cusp to one of the `c_k`, with multiplicity
  one (residue degree `1`) -/
  push_rat : ∀ y : F.Pt 97, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 20) y = {cuspH k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(97)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 97, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M) (category tag corrected after the Stage 3 review of track C: the field carries the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record it replaces) the criterion of `lem:fi` (`[DKSS]`; the jet of order `j` at `c_k = ⟨5⟩^k c₀` of the
  differentials `t^*ω` is given by the matrix `t ⟨5⟩^k T_(j+1)` modulo `2`, `F97.vec (k, j)`): if
  these are independent for `j < m_k` (`F97.Indep`), `f_{t,20}` is a formal immersion at
  `∑ m_k c_k`, for `t = κ₅(T₅)(T₃ - 3 - ⟨3⟩)` of `degree20/export_FI_fast.m` -/
  ident : ∀ m : Fin 8 → ℕ, ∑ k, m k = 20 → F97.Indep (ext8 m) →
    FD.FormalImm 97 20 (ratDivH cuspH m)

theorem map_eq_sum_replicate {β : Type*} (f : Fin 8 → β) (M : Multiset (Fin 8)) :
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

theorem sum_ext8 (m : Fin 8 → ℕ) : ∑ k ∈ Finset.range 8, ext8 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext8, k.isLt]

/-- **The `97` entry of `FICusps` from the (M) identification and the kernel certificates.** -/
theorem fiCusps97_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20}
    (I : Ident97 FD cuspH) :
    ∀ C' : Multiset (F.Pt 97), (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = 20 →
      FD.FormalImm 97 20 (FD.pushFD 20 C') := by
  classical
  intro C' hC hdeg
  -- the label of a rational cusp
  let lab : F.Pt 97 → Fin 8 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := 20) y = {cuspH (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 8 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD 20 C' = ratDivH cuspH m := by
    have e1 : FD.pushFD 20 C' = (C'.map lab).map cuspH := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate]
    rfl
  have hsum : ∑ k, m k = 20 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate (fun k : Fin 8 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (F97.fi97 _ (by rw [sum_ext8]; exact hsum))

/-- The entries of `cuspTable` at `97`. -/
theorem cuspTable_97 : ∀ r ∈ cuspTable, r.p = 97 → r.key = 20 ∧ r.deg = 20 := by decide

/-- **`FICusps` from the four entries other than `97` (still (F)) and the identification at `97`.** -/
theorem fiCusps_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20}
    (hother : ∀ r ∈ cuspTable, r.p ≠ 97 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C'))
    (I : Ident97 FD cuspH) : FICusps FD := by
  intro r hr
  by_cases hp : r.p = 97
  · obtain ⟨hk, hd⟩ := cuspTable_97 r hr hp
    obtain ⟨p, key, deg, file, entry⟩ := r
    simp only at hp hk hd
    subst hp hk hd
    exact fiCusps97_of I
  · exact hother r hr hp

end Paper57.Stage3.Cert

/-! ## The `67` entry -/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI

/-- The divisor `∑_k m_k c_k` on `(X_H)_{𝔽₂}` at `67`. -/
def ratDivH67 {X : X1Model} {F : F2Model} {FD : FIData X F} (cuspH : Fin 11 → FD.Pt 67 21)
    (m : Fin 11 → ℕ) : Multiset (FD.Pt 67 21) :=
  ∑ k, Multiset.replicate (m k) (cuspH k)

/-- A multiplicity vector on the `11` cusps as a function on `ℕ` (zero from `11` on). -/
def ext11 (m : Fin 11 → ℕ) : ℕ → ℕ := fun k => if h : k < 11 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(21, 67)`** of the explicit data of `Data67.lean` with the objects
of `prop:cusps`, for the labelling `cuspH` of the rational cusps of `X_H` (`#H = 3`, key `21`). -/
structure Ident67 {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 11 → FD.Pt 67 21) :
    Prop where
  /-- (M) `π : X₁(67) → X_H` maps each `𝔽₂`-rational cusp to one of the `c_k = ⟨2⟩^k c₀`, with
  multiplicity one -/
  push_rat : ∀ y : F.Pt 67, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 21) y = {cuspH k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(67)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 67, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M) (category tag corrected after the Stage 3 review of track C: the field carries the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record it replaces) the criterion of `lem:fi` as used by `degree21/export_combined_FI.m`: the jet of order `j`
  at `c_k` is given by the matrices `t ⟨2⟩^k T_(j+1)` modulo `2` of the six maps `t`, and
  `F67.vec (k, j)` is their image under the fixed linear projection to the four probes; if these are
  independent for `j < m_k` (`F67.Indep`), `f_{t,21}` is a formal immersion at `∑ m_k c_k` -/
  ident : ∀ m : Fin 11 → ℕ, ∑ k, m k = 21 → F67.Indep (ext11 m) →
    FD.FormalImm 67 21 (ratDivH67 cuspH m)

theorem map_eq_sum_replicate11 {β : Type*} (f : Fin 11 → β) (M : Multiset (Fin 11)) :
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

theorem sum_ext11 (m : Fin 11 → ℕ) : ∑ k ∈ Finset.range 11, ext11 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext11, k.isLt]

/-- **The `67` entry of `FICusps` from the (M) identification and the kernel certificates.** -/
theorem fiCusps67_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 11 → FD.Pt 67 21}
    (I : Ident67 FD cuspH) :
    ∀ C' : Multiset (F.Pt 67), (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = 21 →
      FD.FormalImm 67 21 (FD.pushFD 21 C') := by
  classical
  intro C' hC hdeg
  let lab : F.Pt 67 → Fin 11 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := 21) y = {cuspH (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 11 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD 21 C' = ratDivH67 cuspH m := by
    have e1 : FD.pushFD 21 C' = (C'.map lab).map cuspH := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate11]
    rfl
  have hsum : ∑ k, m k = 21 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate11 (fun k : Fin 11 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (F67.fi67 _ (by rw [sum_ext11]; exact hsum))

/-- The entries of `cuspTable` at `67`. -/
theorem cuspTable_67 : ∀ r ∈ cuspTable, r.p = 67 → r.key = 21 ∧ r.deg = 21 := by decide

/-- **`FICusps` from the three entries other than `67`, `97` (still (F)) and the identifications at
`67` and `97`.** -/
theorem fiCusps_of2 {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20}
    {cuspH' : Fin 11 → FD.Pt 67 21}
    (hother : ∀ r ∈ cuspTable, r.p ≠ 97 → r.p ≠ 67 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C'))
    (I : Ident97 FD cuspH) (I' : Ident67 FD cuspH') : FICusps FD := by
  refine fiCusps_of (fun r hr hp => ?_) I
  by_cases hp' : r.p = 67
  · obtain ⟨hk, hd⟩ := cuspTable_67 r hr hp'
    obtain ⟨p, key, deg, file, entry⟩ := r
    simp only at hp' hk hd
    subst hp' hk hd
    exact fiCusps67_of I'
  · exact hother r hr hp hp'

end Paper57.Stage3.Cert
