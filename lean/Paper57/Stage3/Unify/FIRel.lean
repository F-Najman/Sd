import Paper57.Stage3.Unify.Local8

/-!
# Paper 57, Stage 3, track A: the formal-immersion and relative inputs, restricted and rerouted

Review fixes that change field statements (`review/2026-12-23-stage2-A4-adversarial.md` S1–S7,
`review/2026-12-23-stage2-A5-adversarial.md` S1–S4):

* **(22, 61) through `lem:fi` b)** (A5 S2, A4 S1): the record `check_relative_all.log:12` is a
  formal-immersion check on `X₁(61)` (`H` trivial; case `('full_cusps61_sharp', 22, 0, 0, 1, 4)`,
  base degree `0`, one group of all `30` rational cusps). It is now the record `FI61` (F) on A4's
  `FIData` at `(61, key61fi)`, with its premise as a separate field (`FIInputs9.premise61`,
  (E)+(F), A5 S1: Kato for the newforms with `L(f,1) ≠ 0` and the finite check
  `degree21/verify_sharp61_finite.m`), and `cusps61_22_fi` derives `Z ≠ 0` at `(22, 61)` by A4's
  argument (`fi_exclusion_at`). `lem:relD` (`RelD`) and `Rec61` are no longer used at `61`.
* **Restriction to the keys used** (A4 S6, A5 S3): `FILink`, `LemFIb`, `FIMono` are required only at
  the pairs `(p, key)` of `fiKeys` (resp. `monoKeys`), as `FILinkAt`, `LemFIbAt`, `FIMonoAt`;
  `RelD` only at `(p, key, d, r) = (53, key53, 21, 1)` (`RelD53`). The Stage 2 versions imply the
  restricted ones (`FILink.toAt`, `LemFIb.toAt`, `FIMono.toAt`, `RelD.to53`;
  `FIInputs9.ofFIInputs7` builds `FIInputs9` from Stage 2's `FIInputs7` plus the two new fields at
  `(22, 61)`), so the inputs are narrower. `RelLink` is likewise restricted to `(53, key53)` (`RelLinkAt`, `RelLink.toAt`), and A5's
  `rel_exclusion`, `p53_rel`, `prop_53_of` are re-proved with it (`prop_53_at`).
* **The unused conjunct of the lifts** (A4 W1): `Lift37N`, `Lift43N` drop `¬ X.IsCusp s`.
* **One `X₀(p)`** (task 1): the quotient `Y = X₁(p)/⟨2⟩` of `lem:Y73`, `lem:Y89` is given as
  `Quot2Data` over the core's quotient model (its `X₀(p)` and `X₁(p) → X₀(p)` are the core's), with
  the (M) facts about `Y` only (`Quot2Link`); `H = ⟨2⟩` holds by definition. Stage 2's
  `RelInputs.Q2 : X1Quot` had a second `X₀(p)` with its own `X1QuotLink` facts, and the field `gH2`.

The derivations of Stage 2 (A4's `fi_exclusion`, `fi_known`, `fi_cusps`, `propCuspsFI_of`,
`prop37Rest2_of`, `prop43Rest_of`, A5's `noOrbitFI53L7_of`) are re-proved here with the restricted
hypotheses (same proofs, one key at a time), and so are A5's `rel_exclusion`, `p53_rel`,
`prop_53_of` (`rel_exclusion_at`, `p53_rel_at`, `prop_53_at`).
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.Hecke Paper57.Stage2.FI Paper57.Stage2.Rel

/-! ## Keys -/

/-- The key of the formal-immersion computation at `(d, p) = (22, 61)`: `X_H = X₁(61)` (`H`
trivial), `t` the `12` sharp operators `(σ - 1)(T_n - c₀ - c₁σ)A_q` (`σ = ⟨2⟩`, `n ∈ {2, 3, 5, 7}`,
`q ∈ {3, 5, 7}`, `(c₀, c₁)` from `degree22/strange_eigenvalues61_data.m`) of
`degree22/full_cusps61_sharp.log`, degree `22` (the key is the degree, as in `cuspTable`). -/
def key61fi : ℕ := 22

/-- The pairs `(p, key)` at which A4's `FIData` is used: the five rational-cusp computations of
`cuspTable`, the known-divisor computations at `37` and `43`, the computation at `53` (`key53`) and
the computation at `(22, 61)` (`key61fi`). -/
def fiKeys : List (ℕ × ℕ) :=
  (cuspTable.map fun r => (r.p, r.key)) ++ [(37, key37), (43, key43), (53, key53), (61, key61fi)]

/-- The pairs at which the remark after `lem:fi` (`FIMono`) is used: the entries of `cuspTable`
(padding to the degree of the computation) and `key53` (`D̄ ≤ x̄`). -/
def monoKeys : List (ℕ × ℕ) := (cuspTable.map fun r => (r.p, r.key)) ++ [(53, key53)]

theorem cusp_mem_fiKeys {r : FIEntry} (hr : r ∈ cuspTable) : (r.p, r.key) ∈ fiKeys :=
  List.mem_append_left _ (List.mem_map_of_mem hr)

theorem cusp_mem_monoKeys {r : FIEntry} (hr : r ∈ cuspTable) : (r.p, r.key) ∈ monoKeys :=
  List.mem_append_left _ (List.mem_map_of_mem hr)

theorem key37_mem_fiKeys : ((37 : ℕ), key37) ∈ fiKeys := by decide
theorem key43_mem_fiKeys : ((43 : ℕ), key43) ∈ fiKeys := by decide
theorem key53_mem_fiKeys : ((53 : ℕ), key53) ∈ fiKeys := by decide
theorem key61_mem_fiKeys : ((61 : ℕ), key61fi) ∈ fiKeys := by decide
theorem key53_mem_monoKeys : ((53 : ℕ), key53) ∈ monoKeys := by decide

/-! ## `FILink`, `lem:fi` b) and the remark after it, at one key -/

section At

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (M) A4's `FILink` at one pair `(p, k)`: specialisation commutes with `π_*`, `π_* x ≠ 0`, `π`
maps cusps to cusps and non-cusps to non-cusps. -/
structure FILinkAt (FD : FIData X F) (R : RedModel X F) (p k : ℕ) : Prop where
  /-- (M) `red(π_* x) = π_*(x̄)` -/
  red_push : ∀ x : X.Cl p, FD.redD (FD.push (k := k) x) = FD.pushFD k (R.red x)
  /-- (M) `π_* x ≠ 0` -/
  push_ne : ∀ x : X.Cl p, FD.push (k := k) x ≠ 0
  /-- (M) `π` maps cusps to cusps -/
  push_cusp : ∀ x : X.Cl p, X.IsCusp x → ∀ z ∈ FD.push (k := k) x, FD.IsCusp z
  /-- (M) `π` maps non-cuspidal points to non-cuspidal points -/
  push_noncusp : ∀ x : X.Cl p, ¬ X.IsCusp x → ∀ z ∈ FD.push (k := k) x, ¬ FD.IsCusp z

/-- (E/O) A4's `LemFIb` (`lem:fi` b), `[DKSS, Lemma 4.2]` generalised, `[DKSS, Corollaries 4.3,
4.4, Lemma 8.2]`) at one pair `(p, k)`. -/
def LemFIbAt (FD : FIData X F) (p k : ℕ) : Prop :=
  FD.Premise p k → ∀ xbar : Multiset (FD.Pt p k), FD.FormalImm p k xbar →
    ∀ D₁ D₂ : Multiset (FD.Cl p k), FD.redD D₁ = xbar → FD.redD D₂ = xbar → D₁ = D₂

/-- (O) A4's `FIMono` (the remark after `lem:fi`) at one pair `(p, k)`. -/
def FIMonoAt (FD : FIData X F) (p k : ℕ) : Prop :=
  ∀ x x' : Multiset (FD.Pt p k), FD.FormalImm p k x → x' ≤ x → FD.FormalImm p k x'

/-- The Stage 2 field implies the restricted one (narrowing). -/
theorem FILink.toAt {FD : FIData X F} (h : FILink FD R) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (k : ℕ) : FILinkAt FD R p k :=
  ⟨h.red_push hp h5 k, h.push_ne hp h5 k, h.push_cusp hp h5 k, h.push_noncusp hp h5 k⟩

/-- The Stage 2 field implies the restricted one (narrowing). -/
theorem LemFIb.toAt {FD : FIData X F} (h : LemFIb FD) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (k : ℕ) : LemFIbAt FD p k :=
  fun hpre => h hp h5 hpre

/-- The Stage 2 field implies the restricted one (narrowing). -/
theorem FIMono.toAt {FD : FIData X F} (h : FIMono FD) (p k : ℕ) : FIMonoAt FD p k :=
  fun x x' => h x x'

theorem redD_pushD_at (FD : FIData X F) {p k : ℕ} (hL : FILinkAt FD R p k)
    (D : Multiset (X.Cl p)) : FD.redD (FD.pushD k D) = FD.pushFD k (D.bind R.red) := by
  unfold FIData.redD FIData.pushD FIData.pushFD
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  congr 1
  funext x
  exact hL.red_push x

/-- A4's `fi_exclusion` with the hypotheses at one key. -/
theorem fi_exclusion_at (FD : FIData X F) {p k d : ℕ} (hL : FILinkAt FD R p k)
    (fib : LemFIbAt FD p k) (hX : X1Link X) (hpre : FD.Premise p k) (w : PointOfOrder d p)
    (E' : Multiset (X.Cl p)) {c : X.Cl p} (hc : c ∈ E') (hcusp : X.IsCusp c)
    (hred : E'.bind R.red = R.Dbar w)
    (hfi : FD.FormalImm p k (FD.pushFD k (R.Dbar w))) : False := by
  have h1 : FD.redD (FD.pushD k (X.trace w)) = FD.pushFD k (R.Dbar w) :=
    redD_pushD_at FD hL (X.trace w)
  have h2 : FD.redD (FD.pushD k E') = FD.pushFD k (R.Dbar w) := by
    rw [redD_pushD_at FD hL E', hred]
  have heq := fib hpre _ hfi _ _ h1 h2
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hL.push_ne c)
  have hzE : z ∈ FD.pushD k E' := Multiset.mem_bind.mpr ⟨c, hc, hz⟩
  rw [← heq] at hzE
  obtain ⟨x, hx, hzx⟩ := Multiset.mem_bind.mp hzE
  exact hL.push_noncusp x (hX.trace_not_cusp w x hx) z hzx (hL.push_cusp c hcusp z hz)

/-- A4's `fi_known` with the hypotheses at one key (and the lift without `¬ IsCusp s`). -/
theorem fi_known_at (FD : FIData X F) {RC : RatCusps X} {p k d : ℕ} (hL : FILinkAt FD R p k)
    (fib : LemFIbAt FD p k) (hX : X1Link X) (hRC : RatCuspLink RC R p)
    (hpre : FD.Premise p k) (w : PointOfOrder d p) {y : F.Pt p} (hZ : R.Zfull w = {y})
    {s : X.Cl p} (hs : R.red s = {y}) (hC : R.Cprime w ≠ 0)
    (hfi : FD.FormalImm p k (FD.pushFD k ({y} + R.Cprime w))) : False := by
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun z hz => (Multiset.mem_filter.mp hz).2)
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hC (by rw [← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  have hD : R.Dbar w = {y} + R.Cprime w := by rw [R.Dbar_eq, hZ]
  refine fi_exclusion_at FD hL fib hX hpre w (s ::ₘ C) (Multiset.mem_cons_of_mem hc)
    (hRC.rat_cusp c (hCrat c hc)) ?_ (by rw [hD]; exact hfi)
  rw [Multiset.cons_bind, hs, hCred, hD]

/-- A4's `fi_cusps` (the case `Z = 0` at an entry of `cuspTable`, with padding) with the
hypotheses at the entry's key. -/
theorem fi_cusps_at (FD : FIData X F) {RC : RatCusps X} {r : FIEntry} (hr : r ∈ cuspTable)
    (hL : FILinkAt FD R r.p r.key) (fib : LemFIbAt FD r.p r.key) (mono : FIMonoAt FD r.p r.key)
    (hX : X1Link X) (hR : RedLink R) (hRC : RatCuspLink RC R r.p) (hpre : FD.Premise r.p r.key)
    (rec : FICusps FD) {d : ℕ} (hd0 : 0 < d) (hd : d ≤ r.deg) (w : PointOfOrder d r.p)
    (h0 : R.Zfull w = 0) : False := by
  have hRa := RedLink.toAt hR r.p
  have hD : R.Dbar w = R.Cprime w := by rw [R.Dbar_eq, h0, zero_add]
  have hrat : ∀ c ∈ R.Cprime w, F.kind c = FKind.ratCusp :=
    fun z hz => (Multiset.mem_filter.mp hz).2
  have hdeg : F.divDeg (R.Cprime w) = d := by
    have h1 := Cprime_deg hX hR w
    rw [h0] at h1
    simpa [F2Model.divDeg] using h1
  have hne : R.Cprime w ≠ 0 := by
    rintro h
    rw [h] at hdeg
    simp [F2Model.divDeg] at hdeg
    omega
  obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hne
  set C'' := R.Cprime w + Multiset.replicate (r.deg - d) c₀ with hC''
  have hrat'' : ∀ c ∈ C'', F.kind c = FKind.ratCusp := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact hrat c h
    · rw [Multiset.eq_of_mem_replicate h]; exact hrat c₀ hc₀
  have hdeg'' : F.divDeg C'' = r.deg := by
    rw [hC'', F2Model.divDeg_add, hdeg]
    simp only [F2Model.divDeg, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul,
      ratCusp_deg hRC hRa (hrat c₀ hc₀)]
    omega
  have hfi'' := rec r hr C'' hrat'' hdeg''
  have hfi : FD.FormalImm r.p r.key (FD.pushFD r.key (R.Dbar w)) := by
    refine mono _ _ hfi'' ?_
    rw [hD, hC'', pushFD_add]
    exact Multiset.le_add_right _ _
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Dbar w) (by rw [hD]; exact hrat)
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hD, ← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  exact fi_exclusion_at FD hL fib hX hpre w C hc (hRC.rat_cusp c (hCrat c hc)) hCred hfi

end At

/-! ## `(22, 61)` by `lem:fi` b) -/

section P61

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (F) The formal-immersion record at `(22, 61)` (`degree22/check_relative_all.log` line 12,
`S22_RELATIVE_CASE_FINISHED full_cusps61_sharp PASS 31060`; `degree22/check_relative_all.py` line 8,
case `('full_cusps61_sharp', 22, 0, 0, 1, 4)`: base degree `0`, base rank `0`, one group of all `30`
rational cusps, cap `4`; data `degree22/full_cusps61_sharp_data.m`, regenerated 24 December 2026
and identical to the original by the hashes of `degree22/proof_manifest.json.gz`,
`notes/archive_additions_2026-12-24.md` §3; the rerun
`degree22/check_relative_full_cusps61_sharp_regenerated.log` agrees with lines 8–12): on A4's
`FIData` at `(61, key61fi)` (`X_H = X₁(61)`, `t` the `12` sharp operators of
`degree22/full_cusps61_sharp.log`), `f_{t,22}` is a formal immersion at every sum `x̄` of rational
cusps of degree `22`. The archive checks the dominating profiles (cap `4`); in Stage 3 the record is
replaced by track I's identification `Cert3.Ident61sH` and the kernel theorem `I61.fi61s`, which covers all
divisors directly (rotation, the `V₃`-filtration and a shape cover). Recomputed independently from integral
modular symbols by review A5
(`review/stage2-scratch-A5/check61.py`). -/
def FI61 (FD : FIData X F) : Prop :=
  ∀ xbar : Multiset (F.Pt 61), (∀ c ∈ xbar, F.kind c = FKind.ratCusp) → F.divDeg xbar = 22 →
    FD.FormalImm 61 key61fi (FD.pushFD key61fi xbar)

/-- **`prop:cusps` at `(22, 61)` by `lem:fi` b)** (A4's residual field `cusps61_22`): if `Z = 0`,
then `D̄ = C'` is a sum of rational cusps of degree `22`, `f_{t,22}` is a formal immersion there
(`FI61`), and `D̄` is also the reduction of its rational cuspidal lift, so A4's argument
(`fi_exclusion_at`) applies. -/
theorem cusps61_22_fi (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (FD : FIData X F) (hL : FILinkAt FD R 61 key61fi) (fib : LemFIbAt FD 61 key61fi)
    (hpre : FD.Premise 61 key61fi) (rec : FI61 FD) :
    ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0 := by
  intro w hZ
  have hp : (61 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 61 := by norm_num
  have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
  have hD : R.Dbar w = R.Cprime w := by rw [R.Dbar_eq, h0, zero_add]
  have hrat : ∀ c ∈ R.Dbar w, F.kind c = FKind.ratCusp := by
    rw [hD]; exact fun c hc => (Multiset.mem_filter.mp hc).2
  have hdeg : F.divDeg (R.Dbar w) = 22 := RedModel.divDeg_Dbar hX hR w
  have hRC := S.ratCusp 61 hp h5
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Dbar w) hrat
  have hne : R.Dbar w ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp [F2Model.divDeg] at hdeg
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  exact fi_exclusion_at FD hL fib hX hpre w C hc (hRC.rat_cusp c (hCrat c hc)) hCred
    (rec _ hrat hdeg)

end P61

/-! ## The derived fields with restricted hypotheses -/

section Derived

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- **`PropCuspsFI`** (the formal-immersion part of `prop:cusps`) from the restricted inputs:
the entries of `cuspTable` (`fi_cusps_at`) and `(22, 61)` (`cusps61_22`). -/
theorem propCuspsFI_at (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (FD : FIData X F) (hL : ∀ r ∈ cuspTable, FILinkAt FD R r.p r.key)
    (fib : ∀ r ∈ cuspTable, LemFIbAt FD r.p r.key) (mono : ∀ r ∈ cuspTable, FIMonoAt FD r.p r.key)
    (hpre : ∀ r ∈ cuspTable, FD.Premise r.p r.key) (rec : FICusps FD)
    (cusps61_22 : ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0) :
    PropCuspsFI X F R E := by
  intro d p hl hp w hZ
  have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
  have hb := isLocal_bounds hl
  by_cases h61 : d = 22 ∧ p = 61
  · obtain ⟨rfl, rfl⟩ := h61
    exact cusps61_22 w hZ
  obtain ⟨r, hr, hrp, hrd⟩ := cusp_cover d (by omega) p hl hp h61
  subst hrp
  obtain ⟨hpr, h5⟩ := cuspTable_prime r hr
  exact fi_cusps_at FD hr (hL r hr) (fib r hr) (mono r hr) hX hR (S.ratCusp r.p hpr h5)
    (hpre r hr) rec (by omega) hrd w h0

/-- (F) + (M) `Lift37` without the unused conjunct `¬ X.IsCusp s` (review A4, W1): each `y` of the
second orbit of `O₁₀` at `37` has degree `10` and is the reduction `s̄` of a closed point `s` of
`X₁(37)`. Provenance (review A4, S2): `audit11/stabilizers.log:12`
(`AUDIT37_DECIC_WITNESS_MATCH source=12 verified=true`: the last block of `audit11/stabilizers.m`
builds the reduction of the decic point over `𝔽₂[t]/(f)`, asserts `37·P = 0`, and finds exactly
source `12` among the degree-`10` sources), `audit11/decic_witness.log:1`
(`DECIC37_WITNESS_VERIFIED degree=10 … point_order=37`, from `audit11/verify37_witness.m`); the
other points of the orbit (source `12`, orbit `18`, `Census37Link.o10b_orbit`) are the reductions
of the diamond translates. True for all of `E.O10b_37` when it is exactly that orbit (A4, W2). -/
def Lift37N (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O10b_37, F.deg y = 10 ∧ ∃ s : X.Cl 37, R.red s = {y}

/-- (F) + (M) `Lift43` without the unused conjunct `¬ X.IsCusp s` (review A4, W1): each `y ∈ O₁₄`
at `43` has degree `14` and is the reduction of a closed point of `X₁(43)`
(`degree16/lift43_14.log` line 2, `S16_KNOWN43_DEGREE14_LIFT_MATCH_COMPLETE`, from
`degree16/lift43_14.m`; source `91`, `Census43Link.o14_orbit`; true for all of `E.O14_43` when it is
exactly that orbit, A4 W2). -/
def Lift43N (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O14_43, F.deg y = 14 ∧ ∃ s : X.Cl 43, R.red s = {y}

/-- The Stage 2 lift implies the narrower one. -/
theorem Lift37.toN {E : ExcSets F} (h : Lift37 X F R E) : Lift37N X F R E :=
  fun y hy => ⟨(h y hy).1, let ⟨s, _, hs⟩ := (h y hy).2; ⟨s, hs⟩⟩

/-- The Stage 2 lift implies the narrower one. -/
theorem Lift43.toN {E : ExcSets F} (h : Lift43 X F R E) : Lift43N X F R E :=
  fun y hy => ⟨(h y hy).1, let ⟨s, _, hs⟩ := (h y hy).2; ⟨s, hs⟩⟩

/-- The second part of `Prop37Rest` (A4's `prop37Rest2_of`) from the restricted inputs. -/
theorem prop37Rest2_at (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (FD : FIData X F) (hL : FILinkAt FD R 37 key37) (fib : LemFIbAt FD 37 key37)
    (hpre : FD.Premise 37 key37) (rec : FI37 FD E) (lift : Lift37N X F R E) :
    ∀ w : PointOfOrder 11 37,
      ¬ IsOne (toLocalModel X F R E).O10b_37 ((toLocalModel X F R E).Z w) := by
  intro w h
  have hp : (37 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 37 := by norm_num
  have hRC := S.ratCusp 37 hp h5
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
  obtain ⟨hy10, s, hs⟩ := lift _ hy
  have hc : F.divDeg (R.Cprime w) = 1 := by
    have h1 := Cprime_deg hX hR w
    rw [hZ, divDeg_one, hy10] at h1
    omega
  have hC : R.Cprime w ≠ 0 := by
    rintro h0
    rw [h0] at hc
    simp [F2Model.divDeg] at hc
  exact fi_known_at FD hL fib hX hRC hpre w hZ hs hC
    (rec _ hy _ (fun z hz => (Multiset.mem_filter.mp hz).2) hc)

/-- `Prop43Rest` (A4's `prop43Rest_of`) from the restricted inputs. -/
theorem prop43Rest_at (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (FD : FIData X F) (hL : FILinkAt FD R 43 key43) (fib : LemFIbAt FD 43 key43)
    (hpre : FD.Premise 43 key43) (rec : FI43 FD E) (lift : Lift43N X F R E) :
    Prop43Rest X F R E := by
  intro w h
  have hp : (43 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 43 := by norm_num
  have hRC := S.ratCusp 43 hp h5
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
  obtain ⟨hy14, s, hs⟩ := lift _ hy
  have hc : F.divDeg (R.Cprime w) = 2 := by
    have h1 := Cprime_deg hX hR w
    rw [hZ, divDeg_one, hy14] at h1
    omega
  have hC : R.Cprime w ≠ 0 := by
    rintro h0
    rw [h0] at hc
    simp [F2Model.divDeg] at hc
  exact fi_known_at FD hL fib hX hRC hpre w hZ hs hC
    (rec _ hy _ (fun z hz => (Multiset.mem_filter.mp hz).2) hc)

/-- A5's `noOrbitFI53L7_of` (the case `Z = 0` of `prop:53` without a full orbit) from the
restricted inputs. -/
theorem noOrbitFI53_at (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) (FD : FIData X F)
    (hL : FILinkAt FD R 53 key53) (fib : LemFIbAt FD 53 key53) (mono : FIMonoAt FD 53 key53)
    (hpre : FD.Premise 53 key53) {orb : Bool → Multiset (F.Pt 53)} (rec : FI53L7 FD orb) :
    NoOrbitFI53 X F R orb := by
  intro xbar hrat hdeg hno d w hle
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  have hRC := S.ratCusp 53 hp h5
  have hfi := rec xbar hrat hdeg hno
  obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.mp hle
  have hfi' : FD.FormalImm 53 key53 (FD.pushFD key53 (R.Dbar w)) := by
    refine mono _ _ hfi ?_
    rw [hT, pushFD_add]
    exact Multiset.le_add_right _ _
  have hratD : ∀ c ∈ R.Dbar w, F.kind c = FKind.ratCusp :=
    fun c hc => hrat c (Multiset.mem_of_le hle hc)
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Dbar w) hratD
  have hne : R.Dbar w ≠ 0 := by
    intro h0
    have h1 := RedModel.divDeg_Dbar hX hR w
    have hm := trace_mult_pos hX w
    rw [h0] at h1
    simp only [F2Model.divDeg, Multiset.map_zero, Multiset.sum_zero] at h1
    subst h1
    simp at hm
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  exact fi_exclusion_at FD hL fib hX hpre w C hc (hRC.rat_cusp c (hCrat c hc)) hCred hfi'

end Derived

/-! ## `lem:relD` restricted to `(53, key53, 21, 1)` -/

section Rel53

variable {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}

/-- (E/O) **`lem:relD`** (with `lem:relative`), only where it is used: `p = 53`, `key53`
(`X = X₁(53)`, `H' = ⟨10⟩` of order `13`, `t = (⟨10⟩ - 1)A₃`), degree `d = 21`, `r = 1`, in its
rational form: if the rank condition holds at `x̄`, every effective divisor `D` of degree `21` over
`ℚ` reducing to `x̄` is `R + π^*E` with `E` an effective divisor of degree `1` of `Y` over `ℚ`.
Folded in (documented): the premise at `key53` ((E): `(⟨10⟩ - 1)J₁(53)(ℚ)` is finite by
`lem:finite`, `53` not being strange, so `t(J₁(53)(ℚ)) = 0` by `lem:torsion` b); review A5 checked
the finiteness, `finite53.log`); `f` vanishes on `L` (`t` kills `π^*J_Y` and
`t[R + π^*E₀ - 21c₀] = 0` by `lem:torsion` c)); and the step from `E ∈ Y^{(1)}(W)` to `E` over `ℚ`
(the proof of `prop:53`). Replaces Stage 2's `RelD` at all `(d, r)` and at `(61, key61)` (review
A5, S3; `(22, 61)` now goes through `lem:fi` b), `cusps61_22_fi`). -/
def RelD53 (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) : Prop :=
  ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) →
    ∀ xbar : Multiset (F.Pt 53), RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) →
      ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 → D.bind R.red = xbar →
        ∃ E : Multiset (RD.Y 53 key53).Cl, (E.map (RD.Y 53 key53).deg).sum = 1 ∧
          D = Rd + E.bind RD.pull

/-- The Stage 2 field implies the restricted one (narrowing). -/
theorem RelD.to53 {RD : RelData Q F} {R : RedModel X F} {RC : RatCusps X} (h : RelD RD R RC) :
    RelD53 RD R RC :=
  fun Rd hRd xbar hrank D hD hDx => h relKeys_53 Rd hRd xbar hrank D hD hDx

/-- (M) Track A5's `RelLink` at the one pair `(p, k)` where it is used (`(53, key53)`): `Y` and
`Y → X₀(p)` are valid, and the points above a cusp of `Y` are cusps of `X₁(p)`. -/
structure RelLinkAt (RD : RelData Q F) (p k : ℕ) : Prop where
  /-- closed points of `Y` are Galois orbits of geometric points -/
  Y_valid : (RD.Y p k).Valid
  /-- `Y → X₀(p)` is a morphism over `ℚ` (cusps pull back to cusps) -/
  toX0_valid : (RD.toX0 p k).Valid
  /-- the points above a cusp of `Y` are cusps of `X₁(p)` -/
  pull_cusp : ∀ y : (RD.Y p k).Cl, (RD.Y p k).IsCusp y → ∀ x ∈ RD.pull y, X.IsCusp x

/-- The Stage 2 field implies the restricted one (narrowing). -/
theorem RelLink.toAt {RD : RelData Q F} (h : RelLink RD) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (k : ℕ) : RelLinkAt RD p k :=
  ⟨h.Y_valid hp h5 k, h.toX0_valid hp h5 k, h.pull_cusp hp h5 k⟩

end Rel53

section P53At

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- A5's `rel_exclusion` with `RelLink` at one key. -/
theorem rel_exclusion_at (S : StabInputs X F R) {RD : RelData S.Q F} {p k d : ℕ}
    (hL : RelLinkAt RD p k) (hX : X1Link X) (hp : p.Prime) (h5 : 5 ≤ p) (hmaz : p ∉ mazurPrimes)
    (w : PointOfOrder d p) (B Rd : Multiset (X.Cl p)) (hRd : ∀ c ∈ Rd, S.RC.IsRat c)
    (E : Multiset (RD.Y p k).Cl) (hE : (E.map (RD.Y p k).deg).sum ≤ 1)
    (heq : X.trace w + B = Rd + E.bind RD.pull) : False := by
  have hRC := S.ratCusp p hp h5
  have hmem : X.pt w ∈ Rd + E.bind RD.pull := by
    rw [← heq]; exact Multiset.mem_add.mpr (Or.inl (pt_mem_trace hX w))
  rcases Multiset.mem_add.mp hmem with h | h
  · exact hX.pt_not_cusp w (hRC.rat_cusp _ (hRd _ h))
  · obtain ⟨y, hy, hxy⟩ := Multiset.mem_bind.mp h
    by_cases hc : (RD.Y p k).IsCusp y
    · exact hX.pt_not_cusp w (hL.pull_cusp y hc _ hxy)
    · have hV := hL.Y_valid
      have hdeg : (RD.Y p k).deg y = 1 := by
        have h1 := le_sum_of_mem' (f := (RD.Y p k).deg) hy
        have h2 := hV.deg_pos y
        omega
      have hrat := GMap.rational_image hV (S.quot.X0_valid hp h5) hL.toX0_valid hdeg hc
      exact hmaz (S.mazur p hp hrat)

/-- A5's `p53_rel` with `RelLink` at `(53, key53)` and `RelD53`. -/
theorem p53_rel_at (S : StabInputs X F R) {RD : RelData S.Q F} (hL : RelLinkAt RD 53 key53)
    (relD : RelD53 RD R S.RC) (hX : X1Link X) {d : ℕ} (w : PointOfOrder d 53)
    (B : Multiset (X.Cl 53)) (hdeg : X.divDeg (X.trace w + B) = 21)
    (Fb Rb : Multiset (F.Pt 53)) (hRb : ∀ c ∈ Rb, F.kind c = FKind.ratCusp)
    (hx : (X.trace w + B).bind R.red = Fb + Rb)
    (hrank : RD.RankCond 53 key53 21 1 (Fb + Rb) Rb) : False := by
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  obtain ⟨Rd, hRd, hRdred⟩ := exists_lift (S.ratCusp 53 hp h5) Rb hRb
  rw [← hRdred] at hrank hx
  obtain ⟨E, hE, heq⟩ := relD Rd hRd _ hrank _ hdeg hx
  exact rel_exclusion_at S hL hX hp h5 not_mazur_53 w B Rd hRd E (by rw [hE]) heq

/-- **The field `prop_53`** (`prop:53`; A5's `prop_53_of`, same proof) from `RelLinkAt` at
`(53, key53)`, `RelD53`, the records `Rec53` and `NoOrbitFI53`. -/
theorem prop_53_at (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    {RD : RelData S.Q F} (hL : RelLinkAt RD 53 key53) (relD : RelD53 RD R S.RC)
    {orb : Bool → Multiset (F.Pt 53)} (rec : Rec53 RD orb) (fi : NoOrbitFI53 X F R orb) :
    ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
      (toLocalModel X F R E).Z w ≠ 0 ∧
        ¬ IsOne ((toLocalModel X F R E).SS 53 13) ((toLocalModel X F R E).Z w) := by
  classical
  intro d h9 h21 w
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  have hRC := S.ratCusp 53 hp h5
  have hRa := RedLink.toAt hR 53
  obtain ⟨cb, hcb⟩ : ∃ cb, cb ∈ orb false := Multiset.exists_mem_of_ne_zero (by
    intro h0
    have := rec.orb_deg false
    rw [h0] at this
    simp [F2Model.divDeg] at this)
  obtain ⟨c₀, hc₀, hc₀red⟩ := hRC.lift cb (rec.orb_rat false cb hcb)
  have hcb1 : F.deg cb = 1 := by
    have h1 := hRa.red_deg c₀
    rw [hc₀red, divDeg_one, hRC.rat_deg c₀ hc₀] at h1
    exact h1
  set B := Multiset.replicate (21 - d) c₀ with hBdef
  have hBred : B.bind R.red = Multiset.replicate (21 - d) cb := by
    rw [hBdef, bind_replicate, hc₀red, Multiset.nsmul_singleton]
  have hdeg : X.divDeg (X.trace w + B) = 21 := by
    rw [X_divDeg_add, hX.trace_deg w]
    simp only [hBdef, X1Model.divDeg, Multiset.map_replicate, Multiset.sum_replicate,
      hRC.rat_deg c₀ hc₀, smul_eq_mul, mul_one]
    omega
  have hxb : (X.trace w + B).bind R.red =
      R.Zfull w + (R.Cprime w + Multiset.replicate (21 - d) cb) := by
    rw [Multiset.add_bind, hBred]
    change R.Dbar w + _ = _
    rw [R.Dbar_eq, add_assoc]
  have hCB_rat : ∀ c ∈ R.Cprime w + Multiset.replicate (21 - d) cb, F.kind c = FKind.ratCusp := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact (Multiset.mem_filter.mp h).2
    · rw [Multiset.eq_of_mem_replicate h]; exact rec.orb_rat false cb hcb
  have hCdeg := Cprime_deg hX hR w
  have hCBdeg : F.divDeg (R.Cprime w + Multiset.replicate (21 - d) cb) + F.divDeg (R.Zfull w) =
      21 := by
    rw [F2Model.divDeg_add, divDeg_replicate, hcb1]
    omega
  constructor
  · intro hZ
    have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
    set xb := R.Cprime w + Multiset.replicate (21 - d) cb with hxbdef
    rw [h0, zero_add] at hxb
    rw [h0] at hCBdeg
    simp only [F2Model.divDeg, Multiset.map_zero, Multiset.sum_zero, add_zero] at hCBdeg
    by_cases ho : ∃ i, orb i ≤ xb
    · obtain ⟨i, hi⟩ := ho
      have hsplit : xb = orb i + (xb - orb i) := (add_tsub_cancel_of_le hi).symm
      have hRb : ∀ c ∈ xb - orb i, F.kind c = FKind.ratCusp :=
        fun c hc => hCB_rat c (Multiset.mem_of_le tsub_le_self hc)
      have hRbdeg : F.divDeg (xb - orb i) = 8 := by
        have h1 := F2Model.divDeg_add (orb i) (xb - orb i)
        rw [← hsplit, rec.orb_deg i] at h1
        have h2 : F.divDeg xb = 21 := hCBdeg
        omega
      exact p53_rel_at S hL relD hX w B hdeg (orb i) (xb - orb i) hRb (by rw [hxb, ← hsplit])
        (rec.rank_orb i _ hRb hRbdeg)
    · simp only [not_exists] at ho
      refine fi xb hCB_rat hCBdeg ho w ?_
      rw [R.Dbar_eq, h0, zero_add]
      exact Multiset.le_add_right _ _
  · intro hone
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w hone
    have hk : F.kind y.val = FKind.supersingular := kind_of_toKind_ss hy.1
    have hd : F.deg y.val = 13 := hy.2
    rw [hZ] at hxb hCBdeg
    rw [divDeg_one, hd] at hCBdeg
    exact p53_rel_at S hL relD hX w B hdeg {y.val} _ hCB_rat hxb
      (rec.rank_ss y.val hk hd _ hCB_rat (by omega))

end P53At


/-! ## The restricted input structures -/

/-- The inputs of the formal-immersion arguments (A4's `FIInputs`, A5's `FIInputs7`) with the review
fixes: `FILink`, `LemFIb`, `FIMono` restricted to the keys used, the premises with their correct
categories, and the computation at `(22, 61)` as the record `FI61` with its premise `premise61`. The
lifts at `37` and `43` are in `LocalInputs9` (at the census sources, `Lift37Src`, `Lift43Src`). Categories: (E) external theorem, (O) original theory of the
paper, (M) model comparison, (F) finite computational evidence. The subgroups `H` and the maps `t`
of each key are named in the docstrings and in `Unify/FIParams.lean` (review A4, S3). -/
structure FIInputs9 (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F)
    (orb : Bool → Multiset (F.Pt 53)) : Type 1 where
  /-- Abstract data: the curves `X_H`, `π_*`, the specialisation, `FormalImm`, `J_H`, `t` (A4's
  `FIData`; only the keys of `fiKeys` are constrained). -/
  FD : FIData X F
  /-- (M) specialisation commutes with `π_*`; `π` respects cusps and non-cusps (`FILinkAt`), at the
  keys of `fiKeys` only (review A4, S6). -/
  link : ∀ pk ∈ fiKeys, FILinkAt FD R pk.1 pk.2
  /-- (E/O) `lem:fi` b) (`LemFIbAt`), at the keys of `fiKeys` only. The split between this input and
  the records rests on the meaning of `FormalImm`, which is fixed only by its docstring (review A4,
  S7): with `FormalImm := True` the records are trivial and `lem:fi` b) carries the content, with
  `FormalImm := "at most one divisor reduces to x̄"` the other way round. -/
  fib : ∀ pk ∈ fiKeys, LemFIbAt FD pk.1 pk.2
  /-- (O) the remark after `lem:fi` (`FIMonoAt`), at the keys of `monoKeys` only. -/
  mono : ∀ pk ∈ monoKeys, FIMonoAt FD pk.1 pk.2
  /-- (E)+(F) the premise of `lem:fi` b) at the entries of `cuspTable` (review A4, S4): `t` is a
  tuple of maps `κ(T_n) A_q` with `κ(T_n) J_H(ℚ)` finite, by Kato's theorem for the newforms with
  `L(f, 1) ≠ 0` together with the finite computation that `κ(T_n)` kills the isotypic components with
  `L(f, 1) = 0` (`audit11/export_FI.m`, `degree20/finite_FI_polynomials.m`,
  `degree21/finite_FI_polynomials.m`, `degree20/verify_finite_FI.log`), and `q` an odd prime `≠ p`,
  so `t(J_H(ℚ)) = 0` by `lem:torsion` b). With the manuscript at `d0a14d8` this is the second
  statement of `lem:finite` (endomorphisms in the Hecke algebra killing the abelian subvarieties attached
  to the newforms with `L(f, 1) = 0`); the (F) computation that `κ(T_n)` kills them is UNVERIFIED by the
  Stage 2 and Stage 3 reviews at 61, 67, 97 (Stage 3 blind review, S1). -/
  premise_cusps : ∀ r ∈ cuspTable, FD.Premise r.p r.key
  /-- (E) the premise at `key37`: `t = ⟨2⟩ - 1` on `X₁(37)`, `tJ₁(37)(ℚ)` finite by `lem:finite`
  (`37` not strange), reduction injective on it (`lem:torsion` d)). -/
  premise37 : FD.Premise 37 key37
  /-- (E)+(F) the premise at `key43` (review A4, S4): `t` combines maps `(T₂ + 2)A_q`,
  `q ∈ {3, 5, 7}`; `(T₂ + 2)J₁(43)(ℚ)` is finite by Kato for the newforms with `L(f, 1) ≠ 0` and the
  computation that `T₂ + 2` kills the only orbit with `L(f, 1) = 0` (review A4 `kill.m`,
  `degree16/PROOF.txt` line 130), so `t(J₁(43)(ℚ)) = 0` (`lem:torsion` b)). -/
  premise43 : FD.Premise 43 key43
  /-- (E) the premise at `key53`: `t = (⟨10⟩ - 1)A₃` on `X₁(53)` with `(⟨10⟩ - 1)J₁(53)(ℚ)` finite
  (`lem:finite`, `53` not strange), so `t(J₁(53)(ℚ)) = 0` (`lem:torsion` b)). -/
  premise53 : FD.Premise 53 key53
  /-- (E)+(F) the premise at `key61fi` (review A5, S1): `t` is the tuple of the `12` sharp operators
  `(σ - 1)(T_n - c₀ - c₁σ)A_q` on `X₁(61)`. `(σ - 1)(T_n - c₀ - c₁σ)J₁(61)(ℚ)` is finite by Kato's
  theorem for the newforms with `L(f, 1) ≠ 0` and the finite check that these operators kill the
  only newform with non-trivial character and `L(f, 1) = 0` (the one-dimensional newform of order
  `6`) and map into the winding span: `degree21/verify_sharp61_finite.m`, log
  `degree21/verify_sharp61_finite_native.log` lines 2–5 (`S21_SHARP_FINITE_WINDING_IMAGE p=61 n=6
  q=2,3,5,7 dimension=5 winding_rank=4 verified=true`), `degree21/sharp61_finite_verified.json`
  (sha256 `331ee83e…`, `bfeb5af8…`, `5dab1db3…`); each entry has a factor `A_q` with `q` odd, so
  `t(J₁(61)(ℚ)) = 0` by `lem:torsion` b). Not `lem:finite` as worded at the Stage 2 pin (the
  operators do not kill the `4`-dimensional newform with the same strange character); the
  manuscript `d0a14d8` now refers to the newforms with `L(f, 1) = 0`. Labels (review A, should-fix
  5): in `verify_sharp61_finite_native.log` lines 2–5, `n=6` is the order of the character and
  `q=2,3,5,7` is the index of the Hecke operator `T_n` of the sharp operator
  `(σ - 1)(T_n - c₀ - c₁σ)A_q` (`verify_sharp61_finite.m` line 4: `CyclotomicField(n)`, line 7:
  `for q in [2,3,5,7]`, `DualHeckeOperator(S,q)`); in `degree22/full_cusps61_sharp.log` the same index
  is called `n` and `q ∈ {3, 5, 7}` is the auxiliary prime of `A_q` (e.g. `S22_SHARP_OPERATOR p=61 n=2
  q=3`). -/
  premise61 : FD.Premise 61 key61fi
  /-- (F) the rational-cusp records of `cuspTable` (`FICusps`; files and entries in `cuspTable`,
  `H` and `t` in `Unify/FIParams.lean`; at `37` also `audit11/formal_immersion.json` `results[0]`:
  `N=37, index=18, checked=1921834, status=PASS`, review A4 S5). -/
  cusps : FICusps FD
  /-- (F) the record at `37` (`FI37`; `audit11/decic37.log` line 5; `decic37.m` works on `X₁(37)_{𝔽₂}`
  directly, the image of `⟨2⟩ - 1` on the differentials, dimension `38`, review A4 W4). -/
  fi37 : FI37 FD E
  /-- (F) the record at `43` (`FI43`; `degree16/auxiliary_verified.json`, `known43_cusp_patterns =
  231`). -/
  fi43 : FI43 FD E
  /-- (F) the record at `53` (`FI53L7`; `degree21/verify53_q3.log` line 3). -/
  fi53 : FI53L7 FD orb
  /-- (F) the record at `(22, 61)` (`FI61`; `degree22/check_relative_all.log` line 12). -/
  fi61 : FI61 FD

/-! ## The quotient `Y = X₁(p)/⟨2⟩` over the core's `X₀(p)` -/

/-- Abstract data: the quotient `Y = X₁(p)/⟨2⟩` of `lem:Y73`, `lem:Y89` and `prop:nonordinary`
(closed and geometric points, the maps from `X₁(p)` and to `X₀(p)`), over a given quotient model
`Q` whose `X₀(p)` is reused (Stage 2's `RelInputs.Q2` was a second `X1Quot`, with its own `X₀(p)`,
`X₁(p) → X₀(p)` and their (M) facts). -/
structure Quot2Data {X : X1Model} {G : X1Geom X} (Q : X1Quot G) : Type 1 where
  /-- `Y = X₁(p)/⟨2⟩` -/
  XH : ℕ → GCurve G.Γ
  /-- `X₁(p) → Y` on closed points -/
  piH : ∀ p, X.Cl p → (XH p).Cl
  /-- `X₁(p) → Y` on geometric points -/
  piHg : ∀ p, G.Pt p → (XH p).Pt
  /-- `Y → X₀(p)` (to the `X₀(p)` of `Q`) -/
  rhoH : ∀ p, GMap (XH p) (Q.X0 p)

/-- The quotient model with `X_H = Y`, `H = ⟨2⟩`, and `X₀(p)`, `X₁(p) → X₀(p)` those of `Q`. -/
def Quot2Data.toQuot {X : X1Model} {G : X1Geom X} {Q : X1Quot G} (D : Quot2Data Q) : X1Quot G where
  X0 := Q.X0
  pi0 := Q.pi0
  XH := D.XH
  piH := D.piH
  piHg := D.piHg
  gH := fun _ => 2
  rhoH := D.rhoH

/-- (M) The facts about `Y = X₁(p)/⟨2⟩` (the `X_H` part of C's `X1QuotLink`, for `H = ⟨2⟩`), for
primes `p ≥ 5`. They are true at every prime, but used only at `p ∈ {73, 89}` (`lem:Y73`, `lem:Y89`);
restricting the fields to these two primes would give a smaller input (review A, should-fix 2; not
done here, as it changes the field types). `Quot2Link` does not say `ρ_H ∘ π_H = π₀`; track B's
`lem:Y73` inputs add it (`rho_pi`). -/
structure Quot2Link {X : X1Model} {G : X1Geom X} {Q : X1Quot G} (D : Quot2Data Q) : Prop where
  /-- closed points of `Y` are Galois orbits of geometric points -/
  XH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (D.XH p).Valid
  /-- `Y → X₀(p)` is a morphism over `ℚ` -/
  rhoH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (D.rhoH p).Valid
  /-- `X₁(p) → Y` is a morphism over `ℚ` -/
  piH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (D.toQuot.piHmap p).Valid
  /-- `Y = X₁(p)/⟨2⟩`: two geometric points of `X₁(p)` have the same image on `Y` iff they lie in
  the same `⟨2⟩`-orbit -/
  piH_orbit : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y y' : G.Pt p,
    D.piHg p y = D.piHg p y' ↔ ∃ k, y' = (G.gdia 2)^[k] y

/-- C's `X1QuotLink` for `D.toQuot`, from the core's `X1QuotLink` (the `X₀(p)` part) and
`Quot2Link` (the `Y` part). -/
theorem Quot2Link.toQuotLink {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {D : Quot2Data Q}
    (hQ : X1QuotLink Q) (h : Quot2Link D) : X1QuotLink D.toQuot :=
  ⟨hQ.X0_valid, h.XH_valid, hQ.pi0_valid, h.rhoH_valid, h.piH_valid, h.piH_orbit, hQ.pi0_dia⟩

/-- A5's `RelInputs` with the review fixes: `lem:relD` only at `(53, key53, 21, 1)` (`RelD53`), no
record at `61` (`(22, 61)` is `FIInputs9.fi61`), and the quotient by `⟨2⟩` over the core's `X₀(p)`
(`Quot2Data`, `Quot2Link`). -/
structure RelInputs9 (X : X1Model) (F : F2Model) (R : RedModel X F) (S : StabInputs X F R) :
    Type 1 where
  /-- Abstract data: the quotient `Y = X₁(53)/⟨10⟩`, `π^*`, `Y → X₀(53)`, the rank condition. -/
  RD : RelData S.Q F
  /-- (M) `Y`, `Y → X₀(p)` are valid, `π^*` of a cusp is supported on cusps, at `(53, key53)` only
  (`RelLinkAt`). -/
  link : RelLinkAt RD 53 key53
  /-- (E/O) `lem:relD` at `(53, key53, 21, 1)` only (`RelD53`). -/
  relD : RelD53 RD R S.RC
  /-- the two orbits of `⟨10⟩` on the `𝔽₂`-rational cusps of `X₁(53)_{𝔽₂}` -/
  orb53 : Bool → Multiset (F.Pt 53)
  /-- (F) the records at `53` (`Rec53`; `degree21/verify53_q3.log` lines 2–3). -/
  rec53 : Rec53 RD orb53
  /-- Abstract data: the quotient `Y = X₁(p)/⟨2⟩`, over the core's `X₀(p)` (`Quot2Data`; Stage 2's
  `Q2 : X1Quot` with its own `X₀(p)`, and the field `gH2`, are no longer needed: `H = ⟨2⟩` holds by
  definition in `Y2.toQuot`). -/
  Y2 : Quot2Data S.Q
  /-- (M) the facts about `Y` (`Quot2Link`; the `X₀(p)` part of `X1QuotLink` is the core's). -/
  link2 : Quot2Link Y2
  /-- (O) `lem:Y73`, `lem:Y89` on `Y2.toQuot` (`LemY`; `lem:Y89` with the (E) citation
  `[NajmanVukorepa, §9.4]`, review A5 W4). -/
  lemY : LemY Y2.toQuot

/-! ## Narrowing: the Stage 2 structures give the restricted ones -/

/-- `FIInputs9` from Stage 2's `FIInputs7` and the two new fields at `(22, 61)` (the premise
`premise61` and the record `FI61`, which replace Stage 2's route through `lem:relD` and `Rec61`):
every other field of `FIInputs9` is implied by the corresponding Stage 2 field (the lifts are not
part of `FIInputs9`; `Lift37.toN`, `Lift43.toN` narrow Stage 2's). -/
def FIInputs9.ofFIInputs7 {X : X1Model} {F : F2Model} {R : RedModel X F} {E : ExcSets F}
    {orb : Bool → Multiset (F.Pt 53)} (I : FIInputs7 X F R E orb)
    (premise61 : I.FD.Premise 61 key61fi) (fi61 : FI61 I.FD) : FIInputs9 X F R E orb where
  FD := I.FD
  link := fun pk hpk => by
    have : pk.1.Prime ∧ 5 ≤ pk.1 := by
      simp only [fiKeys, cuspTable, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpk
      rcases hpk with h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    exact FILink.toAt I.link this.1 this.2 pk.2
  fib := fun pk hpk => by
    have : pk.1.Prime ∧ 5 ≤ pk.1 := by
      simp only [fiKeys, cuspTable, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpk
      rcases hpk with h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    exact LemFIb.toAt I.fib this.1 this.2 pk.2
  mono := fun pk _ => FIMono.toAt I.mono pk.1 pk.2
  premise_cusps := I.premise_cusps
  premise37 := I.premise37
  premise43 := I.premise43
  premise53 := I.premise53
  premise61 := premise61
  cusps := I.cusps
  fi37 := I.fi37
  fi43 := I.fi43
  fi53 := I.fi53
  fi61 := fi61

end Paper57.Stage3.Unify
