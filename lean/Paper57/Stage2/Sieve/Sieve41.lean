import Paper57.Stage2.Sieve.Sieve97
import Paper57.Stage2.Sieve.Level41Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `41`

Paper: `sections/05_local.tex` (`α = 1` at `41`, and `α = ⟨a⟩² - 1` for `Z = SS₅ + O_k`; Table 7 row
`41 | O₁₄ | 15, 16`), `sections/06_exceptions.tex` (`prop:41`).

At `41` (`Δ(41)` of order `20`) the closed points of `X₁(41)_{𝔽₂}` of degree `≤ 16` other than the
`𝔽₂`-rational cusps are the ordinary points (degrees `8, …, 16`), the two supersingular points `SS₅`
(one orbit) and the two non-rational cusps `NC₁₀`. A reduction `Z` of degree `≤ 16` is `0`, a sum
of `SS₅`'s and `NC₁₀`'s (excluded by the native certificates: `audit11/supersingular41.log`,
`audit11/P41_NC5_clean.log`, `audit11/P41_cusps.log`, `degree15/exceptional41.log`), purely
ordinary (one point, excluded unless it lies in the orbit of source `79`, which is `O₁₄`; or two
points of degree `8`), or one ordinary point of degree `8, …, 11` plus one `SS₅` (excluded with
`α = σ² - 1`, which kills `SS₅`).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level41

/-- `y` is a census point at `41`. -/
def IsCensusPt41 {F : F2Model} (rep : ℕ → F.Pt 41) (y : F.Pt 41) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 41 ∧ y = F.dia a (rep i)

/-- `y` is in the `Δ(41)`-orbit of the exceptional source `79` (degree `14`, orbit of length `10`). -/
def InOrbit41 {F : F2Model} (rep : ℕ → F.Pt 41) (y : F.Pt 41) : Prop :=
  ∃ a, Nat.Coprime a 41 ∧ y = F.dia a (rep 79)

/-- (M/F) The census at `41` and the facts on the diamond action used there. -/
structure Census41Link (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 41) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ nSrc → F.deg (rep i) = srcDeg blocks i
  /-- (M) the diamond operators preserve degree -/
  deg_dia : ∀ a, Nat.Coprime a 41 → ∀ y : F.Pt 41, F.deg (F.dia a y) = F.deg y
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt41 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `41` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 41, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 41
  /-- (M/F) the two points `SS₅` form one `Δ(41)`-orbit, so `σ²` fixes them for a generator `σ` -/
  ss5_sq : ∀ y : F.Pt 41, F.kind y = FKind.supersingular → F.deg y = 5 →
    ∀ a, IsDiamondOrder 41 a 20 → (F.dia a)^[2] y = y
  /-- (M) `A_q` commutes with the diamond operators -/
  A_dia : ∀ a, Nat.Coprime a 41 → ∀ (q : ℕ) (B : F.Div 41),
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M/F) the orbit of source `79` lies in `O₁₄` (`prop:41`: the `10` reductions of the degree-`14`
  points of the explicit point of Section 3 and its translates) -/
  o14_orbit : ∀ a, Nat.Coprime a 41 → F.dia a (rep 79) ∈ E.O14_41

/-- (F) The records of the sieve at `41`.

Category (F) + (M): the archive computed one representative per `Δ(p)`-orbit of points (and per
relative position of a pair or triple); the statement for all translates also uses that `A_q`
commutes with the diamond operators and that principality is invariant under them (for the
non-rational cusps also the cusp formula of `lem:torsion` c)). The archive's `α` is written in its
`σ = ⟨r⟩⁻¹` (`r = DiamondRoot`), i.e. it is the stated `α` for the generator `a ≡ r⁻¹ (mod p)`,
which the existential `a` covers; where a field fixes the diamond operator (`(⟨2⟩ - 1)`, `(⟨3⟩ - 1)`),
the conversion is stated in that field's docstring. -/
structure Records41 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 41) : Prop where
  /-- (F) one ordinary point outside the orbit of source `79`: `A₃ x` is not principal
  (`degree16/independent_rank_checks.json` entry 0: 433 matrices; the only exception is source `79`,
  `degree16/verify_coverage.py:28`) -/
  single : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → IsCensusPt41 rep y → F.deg y ≤ 16 →
    ¬ InOrbit41 rep y → ¬ H.Principal (H.aDiv 3 {y})
  /-- (F) two ordinary points of degree `8` (entry 1: 42 pair tasks) -/
  pair8 : ∀ y₁ y₂ : F.Pt 41, F.kind y₁ = FKind.ordinary → IsCensusPt41 rep y₁ → F.deg y₁ = 8 →
    F.kind y₂ = FKind.ordinary → IsCensusPt41 rep y₂ → F.deg y₂ = 8 →
    ¬ H.Principal (H.aDiv 3 {y₁, y₂})
  /-- (F) the ordinary part of `O_k + SS₅`, `8 ≤ k ≤ 11`, with `α = σ² - 1` (entry 2: 23 matrices) -/
  mixed : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → IsCensusPt41 rep y → 8 ≤ F.deg y →
    F.deg y ≤ 11 → ∃ a, IsDiamondOrder 41 a 20 ∧
      ¬ H.Principal (H.alphaDiv a [(1, 2), (-1, 0)] 3 {y})
  /-- (F, with the `Δ(41)`-symmetry of the two points) `SS₅`, `2SS₅`, `3SS₅`: `A₃ Z` is not principal
  (`audit11/supersingular41.log`, `audit11/P41_NC5_clean.log`, `degree15/exceptional41.log`) -/
  ss : ∀ Z : Multiset (F.Pt 41), (∀ y ∈ Z, F.kind y = FKind.supersingular ∧ F.deg y = 5) →
    Z ≠ 0 → Multiset.card Z ≤ 3 → ¬ H.Principal (H.aDiv 3 Z)
  /-- (F, with the symmetry) `NC₁₀`, `NC₁₀ + SS₅`: `A₃ Z` is not principal (`audit11/P41_cusps.log`,
  `degree15/exceptional41.log`) -/
  nc : ∀ Z : Multiset (F.Pt 41),
    (∀ y ∈ Z, (F.kind y = FKind.supersingular ∧ F.deg y = 5) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 10)) →
    (∃ y ∈ Z, F.kind y = FKind.nonRatCusp) → F.divDeg Z ≤ 16 → ¬ H.Principal (H.aDiv 3 Z)

/-- The finite check at `41`. -/
lemma Level41.check : ordDegs.all (fun k => decide (8 ≤ k)) = true ∧
    (sortedLists ordDegs 16 1 16).all
      (fun t => t.isEmpty || t.length == 1 || t == [8, 8]) = true ∧
    srcDeg blocks 79 = 14 ∧ 79 ≤ nSrc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma table5Types_41 : table5Types 41 = [(Kind.supersingular, 5), (Kind.nonRationalCusp, 10)] := by
  decide

/-- `σ^k - 1` kills a divisor of points fixed by `σ^k`. -/
lemma alphaDiv_pow_fixed {F : F2Model} (H : HeckeF2 F) {p : ℕ} (a q k : ℕ)
    (Z : Multiset (F.Pt p)) (hfix : ∀ y ∈ Z, (F.dia a)^[k] y = y)
    (hA : ∀ B : F.Div p, H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)) :
    H.alphaDiv a [(1, k), (-1, 0)] q Z = 0 := by
  have hAk : ∀ j (B : F.Div p), H.A q (F.tr ((F.dia a)^[j]) B) =
      F.tr ((F.dia a)^[j]) (H.A q B) := by
    intro j
    induction j with
    | zero => intro B; rw [Function.iterate_zero, F2Model.tr_id, F2Model.tr_id]
    | succ j ih =>
      intro B
      rw [Function.iterate_succ', F2Model.tr_comp, F2Model.tr_comp, hA, ih]
  have hk : F.tr ((F.dia a)^[k]) (H.A q (F.divOf Z)) = H.A q (F.divOf Z) := by
    rw [← hAk, ← F2Model.divOf_map]
    congr 2
    conv_rhs => rw [← Multiset.map_id Z]
    exact Multiset.map_congr rfl hfix
  simp only [HeckeF2.alphaDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.iterate_zero, F2Model.tr_id, one_smul, neg_smul, add_zero, hk]
  abel

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 41}

/-- **Coverage at `41`.** -/
theorem coverage41 (hC : Census41Link F H E rep) (hS : Records41 F H rep)
    (Z : Multiset (F.Pt 41)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 16) :
    Z = 0 ∨ (∃ y ∈ E.O14_41, F.deg y = 14 ∧ Z = {y}) ∨
      ∃ a α q, Nat.Coprime a 41 ∧ q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.alphaDiv a α q Z) := by
  obtain ⟨hD8, hT, h79, h79n⟩ := Level41.check
  simp only [List.all_eq_true, decide_eq_true_eq] at hD8
  simp only [List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hT
  have hle : ∀ y ∈ Z, F.deg y ≤ 16 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hnon : ∀ y : F.Pt 41, F.kind y ≠ FKind.ordinary → F.kind y ≠ FKind.ratCusp → F.deg y ≤ 16 →
      (F.kind y = FKind.supersingular ∧ F.deg y = 5) ∨
        (F.kind y = FKind.nonRatCusp ∧ F.deg y = 10) := by
    intro y h1 h2 h3
    have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
      cases hk : F.kind y <;> simp_all
    have := hC.complete_non y hk h3
    rw [table5Types_41] at this
    rcases hk with hk | hk
    · rw [hk] at this; simp [toKind] at this; exact Or.inl ⟨hk, this⟩
    · rw [hk] at this; simp [toKind] at this; exact Or.inr ⟨hk, this⟩
  have hord8 : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → F.deg y ≤ 16 → 8 ≤ F.deg y :=
    fun y hk hd => hD8 _ (hC.complete_ord y hk hd).2
  set Zo := Z.filter (fun y => F.kind y = FKind.ordinary) with hZo
  set Zn := Z.filter (fun y => ¬ F.kind y = FKind.ordinary) with hZn
  have hsplit : Z = Zo + Zn := (Multiset.filter_add_not _ Z).symm
  have hZoZ : ∀ y ∈ Zo, y ∈ Z ∧ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hZnZ : ∀ y ∈ Zn, y ∈ Z ∧ ¬ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hdegZ : F.divDeg Z = F.divDeg Zo + F.divDeg Zn := by
    conv_lhs => rw [hsplit]
    exact F2Model.divDeg_add _ _
  have hnonZn : ∀ y ∈ Zn, (F.kind y = FKind.supersingular ∧ F.deg y = 5) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 10) := fun y hy =>
    hnon y (hZnZ y hy).2 (hZ y (hZnZ y hy).1) (hle y (hZnZ y hy).1)
  have hcen : ∀ y ∈ Zo, F.kind y = FKind.ordinary ∧ IsCensusPt41 rep y := fun y hy =>
    ⟨(hZoZ y hy).2, (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).1⟩
  have hfin : ∀ (Y : Multiset (F.Pt 41)), ¬ H.Principal (H.aDiv 3 Y) →
      ∃ a α q, Nat.Coprime a 41 ∧ q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.alphaDiv a α q Y) := fun Y h =>
    ⟨1, [(1, 0)], 3, Nat.coprime_one_left 41, by simp, by rwa [← HeckeF2.aDiv_eq_alphaDiv]⟩
  by_cases hZo0 : Zo = 0
  · rw [hZo0, zero_add] at hsplit
    by_cases hZn0 : Zn = 0
    · left; rw [hsplit, hZn0]
    right; right
    rw [hsplit]
    by_cases hnc : ∃ y ∈ Zn, F.kind y = FKind.nonRatCusp
    · exact hfin _ (hS.nc Zn hnonZn hnc (by omega))
    · push Not at hnc
      have hss : ∀ y ∈ Zn, F.kind y = FKind.supersingular ∧ F.deg y = 5 := by
        intro y hy
        rcases hnonZn y hy with h | h
        · exact h
        · exact absurd h.1 (hnc y hy)
      have hcard : Multiset.card Zn * 5 ≤ 16 := by
        have h := Multiset.card_nsmul_le_sum (s := Zn.map F.deg) (a := 5) (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
          rw [(hss y hy).2])
        rw [Multiset.card_map, smul_eq_mul] at h
        unfold F2Model.divDeg at hdegZ hdeg
        omega
      exact hfin _ (hS.ss Zn hss hZn0 (by omega))
  -- the ordinary part
  set t := (Zo.map F.deg).sort (· ≤ ·) with ht
  have htZ : (t : Multiset ℕ) = Zo.map F.deg := Multiset.sort_eq _ _
  have htmem : ∀ x ∈ t, x ∈ ordDegs ∧ 1 ≤ x ∧ 0 < x := by
    intro x hx
    rw [ht, Multiset.mem_sort] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have h1 := (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).2
    have h2 := hD8 _ h1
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
  have hmem := mem_sortedLists _ 16 1 16 t (Multiset.pairwise_sort _ _) htmem (by omega) (by omega)
  rcases hT t hmem with (hnil | h1) | h88
  · exact absurd hnil htne
  · -- one ordinary point
    have hc : Multiset.card Zo = 1 := by
      have : Multiset.card (Zo.map F.deg) = 1 := by rw [← htZ]; simpa using h1
      rwa [Multiset.card_map] at this
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 hc
    have hxZo : x ∈ Zo := by rw [hx]; exact Multiset.mem_singleton_self x
    obtain ⟨hxk, hxc⟩ := hcen x hxZo
    have hxd : F.deg x ≤ 16 := hle x (hZoZ x hxZo).1
    have hdZo : F.divDeg Zo = F.deg x := by rw [hx]; simp [F2Model.divDeg]
    by_cases hZn0 : Zn = 0
    · have hZx : Z = {x} := by rw [hsplit, hZn0, add_zero, hx]
      by_cases horb : InOrbit41 rep x
      · obtain ⟨a, ha, hxa⟩ := horb
        have hdx : F.deg x = 14 := by
          rw [hxa, hC.deg_dia a ha, hC.rep_deg 79 (by norm_num) h79n, h79]
        right; left
        exact ⟨x, hxa ▸ hC.o14_orbit a ha, hdx, hZx⟩
      · right; right
        rw [hZx]
        exact hfin _ (hS.single x hxk hxc hxd horb)
    · -- `O_k + SS₅`
      right; right
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
      have hy0d : 5 ≤ F.deg y0 := by rcases hnonZn y0 hy0 with h | h <;> omega
      have hZnd : F.deg y0 ≤ F.divDeg Zn :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
      have hx8 := hord8 x hxk hxd
      have hss : ∀ y ∈ Zn, F.kind y = FKind.supersingular ∧ F.deg y = 5 := by
        intro y hy
        have : F.deg y ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)
        rcases hnonZn y hy with h | h
        · exact h
        · omega
      obtain ⟨a, ha, hnp⟩ := hS.mixed x hxk hxc hx8 (by omega)
      have hcop := coprime_of_diamondOrder (by decide : Nat.Prime 41) ha
      refine ⟨a, [(1, 2), (-1, 0)], 3, hcop, by simp, ?_⟩
      rw [hsplit, alphaDiv_add, alphaDiv_pow_fixed H a 3 2 Zn
        (fun y hy => hC.ss5_sq y (hss y hy).1 (hss y hy).2 a ha) (hC.A_dia a hcop 3), add_zero, hx]
      exact hnp
  · -- two ordinary points of degree 8, nothing else
    have hZo2 : Zo.map F.deg = {8, 8} := by rw [← htZ, h88]; rfl
    have hc : Multiset.card Zo = 2 := by
      have : Multiset.card (Zo.map F.deg) = 2 := by rw [hZo2]; rfl
      rwa [Multiset.card_map] at this
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hc
    have hdZo : F.divDeg Zo = 16 := by
      unfold F2Model.divDeg; rw [hZo2]; rfl
    have hZn0 : Zn = 0 := by
      by_contra hZn0
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
      have : F.deg y0 ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
      rcases hnonZn y0 hy0 with h | h <;> omega
    have hxZ : x ∈ Zo := by rw [hxy]; simp
    have hyZ : y ∈ Zo := by rw [hxy]; simp
    have hdx : F.deg x = 8 ∧ F.deg y = 8 := by
      rw [hxy] at hZo2
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hZo2
      have h1 : F.deg x ∈ (F.deg x ::ₘ {F.deg y}) := Multiset.mem_cons_self _ _
      have h2 : F.deg y ∈ (F.deg x ::ₘ {F.deg y}) :=
        Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
      rw [hZo2] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    right; right
    rw [hsplit, hZn0, add_zero, hxy]
    exact hfin _ (hS.pair8 x y (hcen x hxZ).1 (hcen x hxZ).2 hdx.1 (hcen y hyZ).1 (hcen y hyZ).2
      hdx.2)

end Coverage

/-- **`hecke_sieve` at `41`** for the real model. -/
theorem hecke_sieve_41 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 41} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census41Link F H E rep) (hS : Records41 F H rep) {d : ℕ} (hd : IsLocal d 41)
    (w : PointOfOrder d 41) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 41 ((toLocalModel X F R E).Z w) := by
  have hdd : d ∈ degs 41 := mem_degs hd
  rw [degs_41] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage41 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) (by omega)
  show R.Zsub w = 0 ∨ (d = 15 ∨ d = 16) ∧ IsOne (toLocalModel X F R E).O14_41 (R.Zsub w)
  rcases hcov with h0 | ⟨y, hyE, hy, h1⟩ | ⟨a, α, q, ha, hq, hnp⟩
  · exact Or.inl (RedModel.Zsub_zero (R := R) w h0)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 14 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr ⟨by omega, x, ?_, hZ⟩
    show x.val ∈ E.O14_41
    rw [hx]; exact hyE
  · obtain ⟨hqp, hq2, -, hq7⟩ := mem_357 hq
    exact absurd (hH.hecke_finite w a α q (Or.inl rfl) ha hqp hq2 (by omega)) hnp

end Paper57.Stage2.Sieve
