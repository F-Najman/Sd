import Paper57.Stage2.Sieve.MixSieve
import Paper57.Stage2.Sieve.Level61Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `61`

Paper: `sections/05_local.tex` (Table `alpha`: `α = σ⁶ - 1` at `61`; `prop:sieve`; Table 7 rows
`61 | SS₁₅ | 15–19, 21, 22` and `61 | SS₂₀, O₂₀ | 21, 22`), `sections/06_exceptions.tex`
(`prop:61`, `O₂₀` = the `6` ordinary closed points of degree `20` forming one orbit of `Δ(61)`).

At `61` (`Δ(61)` of order `30`, `X₁(61)_{𝔽₂}` has ordinary points of degrees `7, …, 22`, the
supersingular points `SS₁₅` (one closed point) and `SS₂₀`, and the non-rational cusps have degree
`30`), a reduction `Z` of degree `≤ 22` is one of:
* `0`, `SS₁₅`, `SS₂₀` (two supersingular points have degree `≥ 30`);
* purely ordinary: excluded by its type record (`α = σ⁶ - 1`), except a single `O₂₀` point in the
  orbit of the archive source `2921`, the only exception of the sieve at `61`
  (`degree21/verify_coverage.py:128`, `ZERO_DIVISOR`), which lies in `O₂₀` (Table 7);
* `O₇ + SS₁₅`: `σ⁶ - 1` kills `SS₁₅` (fixed by `Δ(61)`, being the only closed point of its kind and
  degree), so the record of `(O₇)` applies ("inherited ordinary7 (D6-1)A3 obstruction; SS15 fixed by
  H5 as divisor", `degree22/support_coverage.json`).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level61

/-- `α = σ⁶ - 1`. -/
def alpha61 : List (ℤ × ℕ) := [(1, 6), (-1, 0)]

/-- `y` is a census point at `61`. -/
def IsCensusPt61 {F : F2Model} (rep : ℕ → F.Pt 61) (y : F.Pt 61) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 61 ∧ y = F.dia a (rep i)

/-- (M/F) The census at `61` and the facts on the diamond action used there. -/
structure Census61Link (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 61) :
    Prop where
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 61, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt61 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `61` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 61, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 61
  /-- (M/F) `SS₁₅` is fixed by `Δ(61)` (Table 5: it is the only closed point of its kind and
  degree, and the diamond operators preserve kind and degree) -/
  ss15_fixed : ∀ y : F.Pt 61, F.kind y = FKind.supersingular → F.deg y = 15 →
    ∀ a, Nat.Coprime a 61 → F.dia a y = y
  /-- (M) `A_q` commutes with the diamond operators -/
  A_dia : ∀ a, Nat.Coprime a 61 → ∀ (q : ℕ) (B : F.Div 61),
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M/F) the `Δ(61)`-orbit of the archive source `2921` lies in the exceptional set `O₂₀` of
  Table 7 (`degree21/relative61_o20_independent.json`: degree `20`, closed orbit of length `6`) -/
  o20_orbit : ∀ a, Nat.Coprime a 61 → F.dia a (rep o20Src) ∈ E.O20_61

/-- (F) The records of the sieve at `61`.

Category (F) + (M): the archive computed one representative per `Δ(p)`-orbit of points (and per
relative position of a pair or triple); the statement for all translates also uses that `A_q`
commutes with the diamond operators and that principality is invariant under them (for the
non-rational cusps also the cusp formula of `lem:torsion` c)). The archive's `α` is written in its
`σ = ⟨r⟩⁻¹` (`r = DiamondRoot`), i.e. it is the stated `α` for the generator `a ≡ r⁻¹ (mod p)`,
which the existential `a` covers; where a field fixes the diamond operator (`(⟨2⟩ - 1)`, `(⟨3⟩ - 1)`),
the conversion is stated in that field's docstring. -/
structure Records61 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 61) : Prop where
  /-- (F) pure ordinary types other than `(O₂₀)` (`Level61.types`) -/
  recs : ∀ t ∈ types, ∀ Z : Multiset (F.Pt 61),
    (∀ y ∈ Z, F.kind y = FKind.ordinary ∧ IsCensusPt61 rep y) → Z.map F.deg = (t.degs : Multiset ℕ) →
    ∃ a q, IsDiamondOrder 61 a 30 ∧ q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.alphaDiv a alpha61 q Z)
  /-- (F) + (M) `(O₂₀)` outside the orbit of source `2921`. Provenance: the sieve outcome at the
  degree-20 sources of 61 (run in the folder `degree21` together with the degree-21 sources) is
  asserted by `degree21/verify_coverage.py` lines 126–131 (the only exception is
  `(2921, 20, 6, 'ZERO_DIVISOR')`, all other results `NONPRINCIPAL`), and
  `degree21/independent_rank_checks.json` entry 24 records `5010 = 1763 + 3249 - 2` full-rank
  matrices (all sources of degrees 20, 21 at 61 except `SS₂₀` and source `2921`). The ledger entry
  `Level61.o20` (`degree21/support_coverage.json`, case 93) is the ledger's description of the
  exception, not a sieve record. -/
  o20rec : ∀ y : F.Pt 61, F.kind y = FKind.ordinary → IsCensusPt61 rep y → F.deg y = 20 →
    (¬ ∃ a, Nat.Coprime a 61 ∧ y = F.dia a (rep o20Src)) →
    ∃ a q, IsDiamondOrder 61 a 30 ∧ q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.alphaDiv a alpha61 q {y})

/-- The finite check at `61`: every non-empty sorted list of ordinary degrees of total `≤ 22` other
than `[20]` has a type record; the census blocks are consecutive. -/
lemma Level61.check : blocksChain 1 22 1 blocks nSrc = true ∧
    ordDegs.all (fun k => decide (7 ≤ k)) = true ∧
    (sortedLists ordDegs 22 1 22).all
      (fun t => t.isEmpty || t == [20] || types.any (fun r => r.degs == t)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

lemma table5Types_61 : table5Types 61 = [(Kind.supersingular, 15), (Kind.supersingular, 20)] := by
  decide

/-- `α A_q` is additive. -/
lemma alphaDiv_add {F : F2Model} (H : HeckeF2 F) {p : ℕ} (a : ℕ) (α : List (ℤ × ℕ)) (q : ℕ)
    (Z₁ Z₂ : Multiset (F.Pt p)) :
    H.alphaDiv a α q (Z₁ + Z₂) = H.alphaDiv a α q Z₁ + H.alphaDiv a α q Z₂ := by
  unfold HeckeF2.alphaDiv
  rw [F2Model.divOf_add, map_add]
  simp only [map_add, smul_add]
  exact List.sum_map_add

/-- `σ⁶ - 1` kills a divisor of points fixed by `σ`. -/
lemma alphaDiv61_fixed {F : F2Model} (H : HeckeF2 F) {p : ℕ} (a q : ℕ) (Z : Multiset (F.Pt p))
    (hfix : ∀ y ∈ Z, F.dia a y = y)
    (hA : ∀ B : F.Div p, H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)) :
    H.alphaDiv a alpha61 q Z = 0 := by
  have hiter : ∀ k, ∀ y ∈ Z, (F.dia a)^[k] y = y := by
    intro k
    induction k with
    | zero => intro y _; rfl
    | succ k ih => intro y hy; rw [Function.iterate_succ_apply, hfix y hy, ih y hy]
  have hAk : ∀ k (B : F.Div p), H.A q (F.tr ((F.dia a)^[k]) B) = F.tr ((F.dia a)^[k]) (H.A q B) := by
    intro k
    induction k with
    | zero => intro B; rw [Function.iterate_zero, F2Model.tr_id, F2Model.tr_id]
    | succ k ih =>
      intro B
      rw [Function.iterate_succ', F2Model.tr_comp, F2Model.tr_comp, hA, ih]
  have h6 : F.tr ((F.dia a)^[6]) (H.A q (F.divOf Z)) = H.A q (F.divOf Z) := by
    rw [← hAk, ← F2Model.divOf_map]
    congr 2
    conv_rhs => rw [← Multiset.map_id Z]
    exact Multiset.map_congr rfl (hiter 6)
  simp only [HeckeF2.alphaDiv, alpha61, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.iterate_zero, F2Model.tr_id, one_smul, neg_smul, add_zero, h6]
  abel

/-- A diamond operator of positive order modulo a prime `p` comes from `a` prime to `p`. -/
lemma coprime_of_diamondOrder {p a k : ℕ} (hp : p.Prime) (h : IsDiamondOrder p a k) :
    Nat.Coprime a p := by
  obtain ⟨hk, hmod, -⟩ := h
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hpa
  have h0 : a ^ k % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hpa (Nat.pos_iff_ne_zero.mp hk))
  have h2 := hp.two_le
  rcases hmod with h1 | h1 <;> omega

lemma mem_357 {q : ℕ} (hq : q ∈ [3, 5, 7]) : q.Prime ∧ q ≠ 2 ∧ 7 < 61 ∧ q ≤ 7 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨Nat.prime_three, by decide, by norm_num, by norm_num⟩
  · exact ⟨Nat.prime_five, by decide, by norm_num, by norm_num⟩
  · exact ⟨(by decide : Nat.Prime 7), by decide, by norm_num, by norm_num⟩

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 61}

/-- **Coverage at `61`.** -/
theorem coverage61 (hC : Census61Link F H E rep) (hS : Records61 F H rep)
    (Z : Multiset (F.Pt 61)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 22) :
    Z = 0 ∨ (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 15 ∧ Z = {y}) ∨
      (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 20 ∧ Z = {y}) ∨
      (∃ y ∈ E.O20_61, F.deg y = 20 ∧ Z = {y}) ∨
      ∃ a q, IsDiamondOrder 61 a 30 ∧ q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.alphaDiv a alpha61 q Z) := by
  obtain ⟨hB, hD7, hT⟩ := Level61.check
  simp only [List.all_eq_true, decide_eq_true_eq] at hD7
  simp only [List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, List.any_eq_true]
    at hT
  have hle : ∀ y ∈ Z, F.deg y ≤ 22 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hnon : ∀ y : F.Pt 61, F.kind y ≠ FKind.ordinary → F.kind y ≠ FKind.ratCusp → F.deg y ≤ 22 →
      F.kind y = FKind.supersingular ∧ (F.deg y = 15 ∨ F.deg y = 20) := by
    intro y h1 h2 h3
    have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
      cases hk : F.kind y <;> simp_all
    have := hC.complete_non y hk h3
    rw [table5Types_61] at this
    rcases hk with hk | hk
    · rw [hk] at this
      simp [toKind] at this
      exact ⟨hk, this⟩
    · rw [hk] at this
      simp [toKind] at this
  set Zo := Z.filter (fun y => F.kind y = FKind.ordinary) with hZo
  set Zn := Z.filter (fun y => ¬ F.kind y = FKind.ordinary) with hZn
  have hsplit : Z = Zo + Zn := (Multiset.filter_add_not _ Z).symm
  have hZoZ : ∀ y ∈ Zo, y ∈ Z ∧ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hZnZ : ∀ y ∈ Zn, y ∈ Z ∧ ¬ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hdegZ : F.divDeg Z = F.divDeg Zo + F.divDeg Zn := by
    conv_lhs => rw [hsplit]
    exact F2Model.divDeg_add _ _
  by_cases hZo0 : Zo = 0
  · -- no ordinary point
    rw [hZo0, zero_add] at hsplit
    by_cases hZn0 : Zn = 0
    · left; rw [hsplit, hZn0]
    obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
    have hnZ : ∀ y ∈ Z, F.kind y = FKind.supersingular ∧ (F.deg y = 15 ∨ F.deg y = 20) := by
      intro y hy
      rw [hsplit] at hy
      exact hnon y (hZnZ y hy).2 (hZ y (hZnZ y hy).1) (hle y (hZnZ y hy).1)
    have hcard : Multiset.card Z * 15 ≤ 22 := by
      have h := Multiset.card_nsmul_le_sum (s := Z.map F.deg) (a := 15) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        rcases (hnZ y hy).2 with h | h <;> omega)
      rw [Multiset.card_map, smul_eq_mul] at h
      unfold F2Model.divDeg at hdeg
      omega
    have hZ0 : Z ≠ 0 := by rw [hsplit]; exact hZn0
    have hc1 : Multiset.card Z = 1 := by
      have := Multiset.card_pos.2 hZ0
      omega
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 hc1
    obtain ⟨hk, hd⟩ := hnZ y (Multiset.mem_singleton_self y)
    rcases hd with hd | hd
    · exact Or.inr (Or.inl ⟨y, hk, hd, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hk, hd, rfl⟩))
  -- the ordinary part is not zero
  have hcen : ∀ y ∈ Zo, F.kind y = FKind.ordinary ∧ IsCensusPt61 rep y := fun y hy =>
    ⟨(hZoZ y hy).2, (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).1⟩
  set t := (Zo.map F.deg).sort (· ≤ ·) with ht
  have htZ : (t : Multiset ℕ) = Zo.map F.deg := Multiset.sort_eq _ _
  have htmem : ∀ x ∈ t, x ∈ ordDegs ∧ 1 ≤ x ∧ 0 < x := by
    intro x hx
    rw [ht, Multiset.mem_sort] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have h1 := (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).2
    have h2 := hD7 _ h1
    exact ⟨h1, by omega, by omega⟩
  have htsum : t.sum = F.divDeg Zo := by
    unfold F2Model.divDeg
    rw [← htZ, Multiset.sum_coe]
  have hlen : t.length ≤ t.sum := length_le_sum t fun x hx => (htmem x hx).2.1
  have htne : t ≠ [] := by
    intro hnil
    apply hZo0
    have : Zo.map F.deg = 0 := by rw [← htZ, hnil]; rfl
    exact Multiset.map_eq_zero.1 this
  have hmem := mem_sortedLists _ 22 1 22 t (Multiset.pairwise_sort _ _) htmem (by omega) (by omega)
  have hZo7 : 7 ≤ F.divDeg Zo := by
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hZo0
    have h1 := (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).2
    have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)
    have := hD7 _ h1
    unfold F2Model.divDeg at *
    omega
  -- the sieve divisor of `Z` is that of `Zo`
  have hkill : ∀ a, Nat.Coprime a 61 → ∀ q, H.alphaDiv a alpha61 q Z = H.alphaDiv a alpha61 q Zo := by
    intro a ha q
    by_cases hZn0 : Zn = 0
    · rw [hsplit, hZn0, add_zero]
    have hZn15 : ∀ y ∈ Zn, F.kind y = FKind.supersingular ∧ F.deg y = 15 := by
      intro y hy
      obtain ⟨hk, hd⟩ := hnon y (hZnZ y hy).2 (hZ y (hZnZ y hy).1) (hle y (hZnZ y hy).1)
      have : F.deg y ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)
      exact ⟨hk, by omega⟩
    rw [hsplit, alphaDiv_add, alphaDiv61_fixed H a q Zn
      (fun y hy => hC.ss15_fixed y (hZn15 y hy).1 (hZn15 y hy).2 a ha) (hC.A_dia a ha q), add_zero]
  rcases hT t hmem with (hnil | h20) | ⟨r, hr, hrt⟩
  · exact absurd hnil htne
  · -- `t = [20]`: a single ordinary point of degree `20`, and nothing else
    have hZo1 : ∃ y, Zo = {y} ∧ F.deg y = 20 := by
      have hc : Multiset.card Zo = 1 := by
        have : Multiset.card (Zo.map F.deg) = 1 := by rw [← htZ, h20]; rfl
        rwa [Multiset.card_map] at this
      obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 hc
      refine ⟨y, hy, ?_⟩
      have : Zo.map F.deg = {20} := by rw [← htZ, h20]; rfl
      rw [hy, Multiset.map_singleton, Multiset.singleton_inj] at this
      exact this
    obtain ⟨y, hy, hy20⟩ := hZo1
    have hZn0 : Zn = 0 := by
      by_contra hZn0
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
      obtain ⟨-, hd⟩ := hnon y0 (hZnZ y0 hy0).2 (hZ y0 (hZnZ y0 hy0).1) (hle y0 (hZnZ y0 hy0).1)
      have : F.deg y0 ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
      have : F.divDeg Zo = 20 := by rw [hy]; simp [F2Model.divDeg, hy20]
      omega
    have hZy : Z = {y} := by rw [hsplit, hZn0, add_zero, hy]
    have hyo := hcen y (by rw [hy]; exact Multiset.mem_singleton_self y)
    by_cases horb : ∃ a, Nat.Coprime a 61 ∧ y = F.dia a (rep o20Src)
    · obtain ⟨a, ha, rfl⟩ := horb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hC.o20_orbit a ha, hy20, hZy⟩)))
    · obtain ⟨a, q, ha, hq, hnp⟩ := hS.o20rec y hyo.1 hyo.2 hy20 horb
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, ha, hq, ?_⟩)))
      rw [hZy]; exact hnp
  · obtain ⟨a, q, ha, hq, hnp⟩ := hS.recs r hr Zo hcen (by rw [hrt, htZ])
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, ha, hq, ?_⟩)))
    rw [hkill a (coprime_of_diamondOrder (by decide : Nat.Prime 61) ha) q]
    exact hnp

end Coverage

/-- **`hecke_sieve` at `61`** for the real model. -/
theorem hecke_sieve_61 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 61} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census61Link F H E rep) (hS : Records61 F H rep) {d : ℕ} (hd : IsLocal d 61)
    (w : PointOfOrder d 61) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 61 ((toLocalModel X F R E).Z w) := by
  have hdd : d ∈ degs 61 := mem_degs hd
  rw [degs_61] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage61 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) (by omega)
  show R.Zsub w = 0 ∨
    ((15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) ∧ IsOne ((toLocalModel X F R E).SS 61 15) (R.Zsub w)) ∨
    ((d = 21 ∨ d = 22) ∧ (IsOne ((toLocalModel X F R E).SS 61 20) (R.Zsub w) ∨
      IsOne (toLocalModel X F R E).O20_61 (R.Zsub w)))
  rcases hcov with h0 | ⟨y, hk, hy, h1⟩ | ⟨y, hk, hy, h1⟩ | ⟨y, hyE, hy, h1⟩ | ⟨a, q, ha, hq, hnp⟩
  · exact Or.inl (RedModel.Zsub_zero (R := R) w h0)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 15 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr (Or.inl ⟨by omega, x, ⟨?_, ?_⟩, hZ⟩)
    · show toKind (F.kind x.val) = Kind.supersingular
      rw [hx, hk]; rfl
    · show F.deg x.val = 15
      rw [hx, hy]
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 20 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr (Or.inr ⟨by omega, Or.inl ⟨x, ⟨?_, ?_⟩, hZ⟩⟩)
    · show toKind (F.kind x.val) = Kind.supersingular
      rw [hx, hk]; rfl
    · show F.deg x.val = 20
      rw [hx, hy]
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 20 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr (Or.inr ⟨by omega, Or.inr ⟨x, ?_, hZ⟩⟩)
    show x.val ∈ E.O20_61
    rw [hx]; exact hyE
  · obtain ⟨hqp, hq2, -, hq7⟩ := mem_357 hq
    exact absurd (hH.hecke_61 w a q ha hqp hq2 (by omega)) hnp

end Paper57.Stage2.Sieve
