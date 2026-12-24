import Paper57.Stage3.Cert2.FI43Main
import Paper57.Stage3.Cert.FICuspsAll

/-!
# Paper 57, Stage 3, track G: the `43` entry of `FICusps` from an (M) identification and the kernel theorem

The last (F) entry of Stage 2's `FICusps FD` (formerly `FIInputs10.cusps43`, now `FIInputs10.cH43`, `ident43c`; `degree16/formal_immersion.json`,
`results[N=43]: degree=16 status=PASS rank_cap6=53`) is proved here (`cusps43_of'`, and `cusps43_of` in
`FI43.lean`) from

* the (M) identification `Ident43c FD cuspH` below, as track C's `Ident37c` (`Cert/FICuspsAll.lean`): a labelling
  `cuspH : Fin 21 → FD.Pt 43 16` of the rational cusps `c_k = ⟨3⟩^k c₀` of `X_H = X₁(43)` (`H` trivial, key `16`),
  `push_rat`, `deg1`, and the criterion of `lem:fi` in the form used by `degree16/export_combined_FI.m`;
* the kernel theorem `G43.fi43` (`FI43.lean`).

Then `fiCusps_of5` gives the whole record `FICusps FD` from the five identifications (no (F) entry left).
-/

namespace Paper57.Stage3.Cert2

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI Paper57.Stage3.Cert

/-- The divisor `∑_k m_k c_k` on `(X_H)_{𝔽₂}` at `43`. -/
def ratDivH43 {X : X1Model} {F : F2Model} {FD : FIData X F} (cuspH : Fin 21 → FD.Pt 43 16)
    (m : Fin 21 → ℕ) : Multiset (FD.Pt 43 16) :=
  ∑ k, Multiset.replicate (m k) (cuspH k)

/-- A multiplicity vector on the `21` cusps as a function on `ℕ` (zero from `21` on). -/
def ext21 (m : Fin 21 → ℕ) : ℕ → ℕ := fun k => if h : k < 21 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(16, 43)`** of the explicit data of `Data43G.lean` with the objects of
`prop:cusps`, for the labelling `cuspH` of the rational cusps of `X_H` (`H` trivial, `X_H = X₁(43)`, key `16`). -/
structure Ident43c {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 21 → FD.Pt 43 16) :
    Prop where
  /-- (M) `π : X₁(43) → X_H` (the identity of `X₁(43)`) maps each `𝔽₂`-rational cusp to one of the
  `c_k = ⟨3⟩^k c₀`, with multiplicity one -/
  push_rat : ∀ y : F.Pt 43, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 16) y = {cuspH k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(43)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 43, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M), with (F) data (the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track G) the criterion of `lem:fi` (`[DKSS]`) as used by `degree16/export_combined_FI.m` with the parameters of
  `degree16/run_fi.py` line 4 (`P=43, Ind=21, Tn=2, Q=3,5,7`): the jet of order `j` at `c_k` is given by the
  matrices `t ⟨3⟩^k T_(j+1)` modulo `2` of the three maps `t = κ(T₂)(T_q - q - ⟨q⟩)`, `q ∈ {3, 5, 7}`, and
  `G43.vec (k, j)` is their image under the fixed linear projection to four random probes
  (`SetSeed(20261028)`); if these are independent for `j < m_k` (`G43.Indep`), `f_{t,16}` is a formal
  immersion at `∑ m_k c_k` -/
  ident : ∀ m : Fin 21 → ℕ, ∑ k, m k = 16 → G43.Indep (ext21 m) →
    FD.FormalImm 43 16 (ratDivH43 cuspH m)

theorem map_eq_sum_replicate21 {β : Type*} (f : Fin 21 → β) (M : Multiset (Fin 21)) :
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

theorem sum_ext21 (m : Fin 21 → ℕ) : ∑ k ∈ Finset.range 21, ext21 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext21, k.isLt]

/-- **The `43` entry from the (M) identification and certificates of all configurations.** -/
theorem fiCusps43_of' (hjobs : ∀ c ∈ G43.confsC, ∃ ents cert, G43.jobOK (G43.decode c) ents cert = true)
    {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16}
    (I : Ident43c FD cuspH) :
    ∀ C' : Multiset (F.Pt 43), (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = 16 →
      FD.FormalImm 43 16 (FD.pushFD 16 C') := by
  classical
  intro C' hC hdeg
  let lab : F.Pt 43 → Fin 21 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := 16) y = {cuspH (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 21 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD 16 C' = ratDivH43 cuspH m := by
    have e1 : FD.pushFD 16 C' = (C'.map lab).map cuspH := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate21]
    rfl
  have hsum : ∑ k, m k = 16 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate21 (fun k : Fin 21 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (G43.fi43_of hjobs _ (by rw [sum_ext21]; exact hsum))

/-- The entries of `cuspTable` at `43`. -/
theorem cuspTable_43 : ∀ r ∈ cuspTable, r.p = 43 → r.key = 16 ∧ r.deg = 16 := by decide

/-- **The field `cusps43` of `FIInputs10`** (the `43` entry of `FICusps`), from `Ident43c`. -/
theorem cusps43_of' (hjobs : ∀ c ∈ G43.confsC, ∃ ents cert, G43.jobOK (G43.decode c) ents cert = true)
    {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16}
    (I : Ident43c FD cuspH) :
    ∀ r ∈ cuspTable, r.p = 43 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C') := by
  intro r hr hp
  obtain ⟨hk, hd⟩ := cuspTable_43 r hr hp
  obtain ⟨p, key, deg, file, entry⟩ := r
  simp only at hp hk hd
  subst hp hk hd
  exact fiCusps43_of' hjobs I

end Paper57.Stage3.Cert2
