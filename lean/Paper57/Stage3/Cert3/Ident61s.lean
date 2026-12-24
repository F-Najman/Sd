import Paper57.Stage3.Unify.FIRel
import Paper57.Stage3.Cert3.FI61s
import Paper57.Stage3.Cert3.Proj61s

/-!
# Paper 57, Stage 3, track I: the record `FI61` at `(22, 61)` from an (M) identification and the kernel

Replaces the (F) field `fi61 : FI61 FD` (`Stage3/Unify/FIRel.lean`; `degree22/check_relative_all.log`
line 12) by the (M) identification `Ident61s FD cusp` of the explicit jets of `Data61s.lean` with the
objects of `lem:fi` b) at `(22, 61)` (`X_H = X₁(61)`, key `key61fi = 22`), plus the kernel theorems
`I61.fi61s` (`FI61s.lean`) and `I61.indepFull_of_indep` (`Proj61s.lean`): `fi61_of : Ident61s FD cusp → FI61 FD`.
The endpoint uses `Ident61sH` and `fi61_ofH` (without `deg1`, which follows from the Stage 2 links); `Ident61s` and
`fi61_of` are kept as the intermediate step. The identification is logically equivalent to the record given the
kernel theorem (proved by the Stage 3 review of track I); the gain is that the finite linear algebra is
kernel-checked.

The identification is as narrow as track C's `Ident61` (`Cert/FICusps61.lean`) and points in the safe
direction: explicit independence implies `FormalImm`.
-/

namespace Paper57.Stage3.Cert3

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage3.Unify

/-- The divisor `∑_k m_k c_k` on `X₁(61)_{𝔽₂}` (as points of `X_H`, `H` trivial, key `key61fi`). -/
def ratDiv61s {X : X1Model} {F : F2Model} {FD : FIData X F} (cusp : Fin 30 → FD.Pt 61 key61fi)
    (m : Fin 30 → ℕ) : Multiset (FD.Pt 61 key61fi) :=
  ∑ k, Multiset.replicate (m k) (cusp k)

/-- A multiplicity vector on the `30` cusps as a function on `ℕ` (zero from `30` on). -/
def ext30 (m : Fin 30 → ℕ) : ℕ → ℕ := fun k => if h : k < 30 then m ⟨k, h⟩ else 0

/-- (M) **The identification at `(22, 61)`** of the explicit data of `Data61s.lean` with the objects of
`lem:fi` b) at `(22, 61)`, for a labelling `cusp` of the rational cusps of `X_H = X₁(61)` (key
`key61fi`). -/
structure Ident61s {X : X1Model} {F : F2Model} (FD : FIData X F) (cusp : Fin 30 → FD.Pt 61 key61fi) :
    Prop where
  /-- (M) `π : X₁(61) → X_H` (`H` trivial) maps each `𝔽₂`-rational cusp to one of the
  `c_k = ⟨r⟩^k c₀` (`r = 2`, the `DiamondRoot` of `degree22/full61/units_data.m`, in the archive's direction
  `A·D^k`; review I), with
  multiplicity one -/
  push_rat : ∀ y : F.Pt 61, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := key61fi) y = {cusp k}
  /-- (M) the `𝔽₂`-rational cusps of `X₁(61)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ y : F.Pt 61, F.kind y = FKind.ratCusp → F.deg y = 1
  /-- (E/O)+(M), with (F) data (the criterion of the paragraph before `lem:fi`, `[DKSS, Prop. 5.3]`; review I) the
  criterion as used by `degree22/check_relative_all.py` (case
  `full_cusps61_sharp`, base degree `0`): the jet of order `j < 22` at `c_k` of `f_{t,22}` is column `j`
  of `RelativeCuspJets[k+1]` of `degree22/full_cusps61_sharp_data.m`, i.e. of the matrices
  `A ⟨r⟩^k (a_(j+1)(f_i))_i` modulo `2` stacked over the `12` sharp operators `A` of
  `degree22/sharp_cotangent_full61.m`, which is `I61.fvec (k, j)` (bit `i` = row `i`, `Data61sFull.lean`);
  if these columns are independent for `j < m_k` (`I61.IndepFull`), `f_{t,22}` is a formal immersion
  at `∑ m_k c_k` -/
  ident : ∀ m : Fin 30 → ℕ, ∑ k, m k = 22 → I61.IndepFull (ext30 m) →
    FD.FormalImm 61 key61fi (ratDiv61s cusp m)

theorem map_eq_sum_replicate30 {β : Type*} (f : Fin 30 → β) (M : Multiset (Fin 30)) :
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

theorem sum_ext30 (m : Fin 30 → ℕ) : ∑ k ∈ Finset.range 30, ext30 m k = ∑ k, m k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext30, k.isLt]

/-- **The record `FI61` at `(22, 61)` from the (M) identification and the kernel certificates.** -/
theorem fi61_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cusp : Fin 30 → FD.Pt 61 key61fi}
    (I : Ident61s FD cusp) : FI61 FD := by
  classical
  intro C' hC hdeg
  let lab : F.Pt 61 → Fin 30 := fun y =>
    if h : F.kind y = FKind.ratCusp then Classical.choose (I.push_rat y h) else 0
  have hlab : ∀ y ∈ C', FD.pushF (k := key61fi) y = {cusp (lab y)} := by
    intro y hy
    simp only [lab, dif_pos (hC y hy)]
    exact Classical.choose_spec (I.push_rat y (hC y hy))
  set m : Fin 30 → ℕ := fun k => (C'.map lab).count k with hm
  have hpush : FD.pushFD key61fi C' = ratDiv61s cusp m := by
    have e1 : FD.pushFD key61fi C' = (C'.map lab).map cusp := by
      unfold FIData.pushFD
      rw [Multiset.bind_congr hlab, Multiset.bind_singleton, Multiset.map_map]
      rfl
    rw [e1, map_eq_sum_replicate30]
    rfl
  have hsum : ∑ k, m k = 22 := by
    have h1 : ∑ k, m k = Multiset.card (C'.map lab) := by
      have := congrArg Multiset.card (map_eq_sum_replicate30 (fun k : Fin 30 => k) (C'.map lab))
      rw [Multiset.map_id', Multiset.card_sum] at this
      simp only [Multiset.card_replicate] at this
      rw [this]
    have h2 : F.divDeg C' = Multiset.card C' := by
      unfold F2Model.divDeg
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun y hy => I.deg1 y (hC y hy))]
      simp
    rw [h1, Multiset.card_map, ← h2, hdeg]
  rw [hpush]
  exact I.ident m hsum (I61.indepFull_of_indep (I61.fi61s _ (by rw [sum_ext30]; exact hsum)))

/-- `Ident61s` without `deg1` (as track H's `Ident61H`). The dropped field
  « (M) the `𝔽₂`-rational cusps of `X₁(61)_{𝔽₂}` have degree `1` »
is derived from the Stage 2 links (`Ident61sH.toIdent61s`). -/
structure Ident61sH {X : X1Model} {F : F2Model} (FD : FIData X F) (cusp : Fin 30 → FD.Pt 61 key61fi) :
    Prop where
  /-- (M) `π : X₁(61) → X_H` (`H` trivial) maps each `𝔽₂`-rational cusp to one of the
  `c_k = ⟨r⟩^k c₀`, with multiplicity one (as in `Ident61s.push_rat`) -/
  push_rat : ∀ y : F.Pt 61, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := key61fi) y = {cusp k}
  /-- (E/O)+(M), with (F) data: the criterion of `[DKSS, Prop. 5.3]` for the full jets (as in `Ident61s.ident`) -/
  ident : ∀ m : Fin 30 → ℕ, ∑ k, m k = 22 → I61.IndepFull (ext30 m) →
    FD.FormalImm 61 key61fi (ratDiv61s cusp m)

/-- `Ident61s` from `Ident61sH` and Stage 2's (M) links at `p = 61` (`RatCuspLink RC R 61`,
`RedLinkAt R 61`); `deg1` is `FI.ratCusp_deg`. -/
theorem Ident61sH.toIdent61s {X : X1Model} {F : F2Model} {FD : FIData X F}
    {cusp : Fin 30 → FD.Pt 61 key61fi} {R : RedModel X F} {RC : RatCusps X}
    (hRC : RatCuspLink RC R 61) (hR : RedLinkAt R 61) (I : Ident61sH FD cusp) : Ident61s FD cusp :=
  { I with deg1 := fun _ hy => ratCusp_deg hRC hR hy }

/-- **The record `FI61` at `(22, 61)` from `Ident61sH` and the Stage 2 links at `61`.** -/
theorem fi61_ofH {X : X1Model} {F : F2Model} {FD : FIData X F} {cusp : Fin 30 → FD.Pt 61 key61fi}
    {R : RedModel X F} {RC : RatCusps X} (hRC : RatCuspLink RC R 61) (hR : RedLinkAt R 61)
    (I : Ident61sH FD cusp) : FI61 FD :=
  fi61_of (I.toIdent61s hRC hR)

end Paper57.Stage3.Cert3
