import Paper57.Stage3.Cert2.FI53Main
import Paper57.Stage3.Cert.Rec53
import Paper57.Stage2.Rel.Local7

/-!
# Paper 57, Stage 3, track G: the record `FI53L7` from an (M) identification and the kernel theorem

Stage 2's `Paper57.Stage2.Rel.FI53L7 FD orb` ((F), `degree21/verify53_q3.log` line 3, `C_21: all 78626
profiles PASS with t = (<10>-1)A_3`; field `fi53` of `FIInputs7`, `FIInputs9`; in the endpoint `LocalInputs10.ident53G` with `Ident53GH`) is proved here
(`fi53L7_of'`, and `fi53L7_of` in `FI53.lean`) from

* the (M) identification `Ident53G FD orb cusp` below: a labelling `cusp : Fin 26 → F.Pt 53` of the
  `𝔽₂`-rational cusps of `X₁(53)_{𝔽₂}` (`cusp k = ⟨g⟩^k c₀`, `g = DiamondRoot` of `full53/units_data.m`), the
  two orbits of `⟨10⟩` as the even and the odd cusps, and the criterion of `lem:fi` at key `53`
  (`X_H = X₁(53)`, `t = (⟨10⟩ - 1)A₃`): if the jets `G53.vec (k, j) = t D^k q_(j+1)` (`j < m_k`) are
  independent, `f_{t,21}` is a formal immersion at `∑ m_k c_k`;
* the kernel theorem `G53.fi53` (`FI53.lean`): independence for every `m` of degree `21` with a zero in each
  parity class.

The step from the archive's dominating profiles to all divisors, which Stage 2 folded into the record (the
action of `Δ(53)`), is here the rotation `indep_of_rot` (kernel check `rotCheck` that `D` maps the jet at
`c_k` to the jet at `c_(k+1)`) inside the kernel theorem, so it is no longer part of an (M) or (F) input.
-/

namespace Paper57.Stage3.Cert2

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Rel
  Paper57.Stage2.FI Paper57.Stage3.Cert

/-- (M) **The identification at `53` (case `C_21`)** of the explicit data of `Data53G.lean` with the objects
of `prop:53`, for the labelling `cusp` of the rational cusps. -/
structure Ident53G {X : X1Model} {F : F2Model} (FD : FIData X F) (orb : Bool → Multiset (F.Pt 53))
    (cusp : Fin 26 → F.Pt 53) : Prop where
  /-- (M) `c_k = ⟨g⟩^k c₀` is an `𝔽₂`-rational cusp of `X₁(53)_{𝔽₂}` -/
  rat : ∀ k, F.kind (cusp k) = FKind.ratCusp
  /-- (M) of degree `1` -/
  deg1 : ∀ k, F.deg (cusp k) = 1
  /-- (M) the `c_k` are distinct (`Δ(53)/±1` acts simply transitively on the `26` rational cusps) -/
  inj : Function.Injective cusp
  /-- (M) and they are all the rational cusps -/
  surj : ∀ c : F.Pt 53, F.kind c = FKind.ratCusp → ∃ k, cusp k = c
  /-- (M) the two orbits of `⟨10⟩` are the even and the odd cusps (`⟨10⟩` generates `⟨g²⟩`; `export53G.py`
  asserts `D² ∈ ⟨D^{log 10}⟩`, as `verify53_q3.py` does) -/
  orb_eq : ∀ i, orb i = orbOf cusp i
  /-- (E/O)+(M), with (F) data (the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track G) the criterion of `lem:fi` (`[DKSS]`) at key `53` (`X_H = X₁(53)`, `π` the identity,
  `t = (⟨10⟩ - 1)A₃`): the jet of order `j` at `c_k` of the differentials `t^*ω` is the column
  `t D^k q_(j+1)` of `degree21/verify53_q3.py` (case `C_21`; `G53.vec (k, j)`, `Data53G.lean`); if these are
  independent for `j < m_k` (`G53.Indep`), `f_{t,21}` is a formal immersion at `∑ m_k c_k` -/
  ident : ∀ m : Fin 26 → ℕ, ∑ k, m k = 21 → G53.Indep (ext26 m) →
    FD.FormalImm 53 key53 (FD.pushFD key53 (ratDiv cusp m))

/-- A divisor not containing the orbit `i` misses a cusp of parity `i`. -/
theorem exists_zero_of_not_le {F : F2Model} {cusp : Fin 26 → F.Pt 53} (hinj : Function.Injective cusp)
    (r : Fin 26 → ℕ) (i : Bool) (h : ¬ orbOf cusp i ≤ ratDiv cusp r) :
    ∃ k : Fin 26, k.val % 2 = i.toNat ∧ r k = 0 := by
  classical
  by_contra hn
  push_neg at hn
  apply h
  have hnd : (orbOf cusp i).Nodup := Multiset.Nodup.map hinj (Finset.nodup _)
  rw [Multiset.le_iff_subset hnd]
  intro c hc
  rw [orbOf, Multiset.mem_map] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rw [← Multiset.count_pos, count_ratDiv hinj]
  exact Nat.pos_of_ne_zero (hn k hk)

/-- **`FI53L7` from the (M) identification and certificates of all configurations.** -/
theorem fi53L7_of' (hjobs : ∀ c ∈ G53.confsC, ∃ ents cert, G53.jobOK (G53.decode c) ents cert = true)
    {X : X1Model} {F : F2Model} {FD : FIData X F} {orb : Bool → Multiset (F.Pt 53)}
    {cusp : Fin 26 → F.Pt 53} (I : Ident53G FD orb cusp) : FI53L7 FD orb := by
  classical
  intro xbar hrat hdeg hno
  obtain ⟨r, rfl⟩ := exists_ratDiv I.inj I.surj xbar hrat
  have hsum : ∑ k, r k = 21 := by
    rw [divDeg_of_deg1 I.deg1 _ (fun c hc => I.surj c (hrat c hc)), card_ratDiv] at hdeg
    exact hdeg
  obtain ⟨ke, hke, hre⟩ := exists_zero_of_not_le I.inj r false (by rw [← I.orb_eq]; exact hno false)
  obtain ⟨ko, hko, hro⟩ := exists_zero_of_not_le I.inj r true (by rw [← I.orb_eq]; exact hno true)
  refine I.ident r hsum (G53.fi53_of hjobs (ext26 r) (by rw [sum_ext26]; exact hsum) ?_ ?_)
  · refine ⟨ke.val, ke.isLt, by simpa using hke, ?_⟩
    simp [ext26, ke.isLt, hre]
  · refine ⟨ko.val, ko.isLt, by simpa using hko, ?_⟩
    simp [ext26, ko.isLt, hro]

end Paper57.Stage3.Cert2
