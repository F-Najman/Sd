import Paper57.Stage2.Sieve.Sieve61
import Paper57.Stage2.Sieve.Level97Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `97`

Paper: `sections/05_local.tex` (Table `alpha` at `97`; `prop:sieve`; Table 7 row
`97 | SS₁₆ | 16–22`). At `97` the closed points of `X₁(97)_{𝔽₂}` of degree `≤ 22` other than the
`𝔽₂`-rational cusps are the ordinary points (degrees `10, …, 22`) and the supersingular points `SS₁₆`
(the non-rational cusps have degree `24`). So a reduction `Z` of degree `≤ 22` is `0`, one `SS₁₆`
(an ordinary point and an `SS₁₆` have degree `≥ 26`), or purely ordinary, and then it is excluded by
its type record, with one of the three `α` of Table `alpha` (`alphas97`).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level97

/-- `y` is a census point at `97`. -/
def IsCensusPt97 {F : F2Model} (rep : ℕ → F.Pt 97) (y : F.Pt 97) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 97 ∧ y = F.dia a (rep i)

/-- (M/F) The census at `97`. -/
structure Census97Link (F : F2Model) (rep : ℕ → F.Pt 97) : Prop where
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 97, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt97 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `97` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 97, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 97

/-- (F) The type records of the sieve at `97` (`Level97.types`).

Category (F) + (M): the archive computed one representative per `Δ(p)`-orbit of points (and per
relative position of a pair or triple); the statement for all translates also uses that `A_q`
commutes with the diamond operators and that principality is invariant under them (for the
non-rational cusps also the cusp formula of `lem:torsion` c)). The archive's `α` is written in its
`σ = ⟨r⟩⁻¹` (`r = DiamondRoot`), i.e. it is the stated `α` for the generator `a ≡ r⁻¹ (mod p)`,
which the existential `a` covers; where a field fixes the diamond operator (`(⟨2⟩ - 1)`, `(⟨3⟩ - 1)`),
the conversion is stated in that field's docstring. -/
structure Records97 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 97) : Prop where
  /-- (F) pure ordinary types -/
  recs : ∀ t ∈ types, ∀ Z : Multiset (F.Pt 97),
    (∀ y ∈ Z, F.kind y = FKind.ordinary ∧ IsCensusPt97 rep y) → Z.map F.deg = (t.degs : Multiset ℕ) →
    ∃ α a q, α ∈ alphas97 ∧ IsDiamondOrder 97 a 48 ∧ q ∈ [3, 5, 7] ∧
      ¬ H.Principal (H.alphaDiv a α q Z)

/-- The finite check at `97`. -/
lemma Level97.check : ordDegs.all (fun k => decide (10 ≤ k)) = true ∧
    (sortedLists ordDegs 22 1 22).all
      (fun t => t.isEmpty || types.any (fun r => r.degs == t)) = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

lemma table5Types_97 : table5Types 97 = [(Kind.supersingular, 16)] := by decide

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {rep : ℕ → F.Pt 97}

/-- **Coverage at `97`.** -/
theorem coverage97 (hC : Census97Link F rep) (hS : Records97 F H rep)
    (Z : Multiset (F.Pt 97)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 22) :
    Z = 0 ∨ (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 16 ∧ Z = {y}) ∨
      ∃ α a q, α ∈ alphas97 ∧ IsDiamondOrder 97 a 48 ∧ q ∈ [3, 5, 7] ∧
        ¬ H.Principal (H.alphaDiv a α q Z) := by
  obtain ⟨hD, hT⟩ := Level97.check
  simp only [List.all_eq_true, decide_eq_true_eq] at hD
  simp only [List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, List.any_eq_true]
    at hT
  have hle : ∀ y ∈ Z, F.deg y ≤ 22 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hnon : ∀ y : F.Pt 97, F.kind y ≠ FKind.ordinary → F.kind y ≠ FKind.ratCusp → F.deg y ≤ 22 →
      F.kind y = FKind.supersingular ∧ F.deg y = 16 := by
    intro y h1 h2 h3
    have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
      cases hk : F.kind y <;> simp_all
    have := hC.complete_non y hk h3
    rw [table5Types_97] at this
    rcases hk with hk | hk
    · rw [hk] at this
      simp [toKind] at this
      exact ⟨hk, this⟩
    · rw [hk] at this
      simp [toKind] at this
  have hord10 : ∀ y ∈ Z, F.kind y = FKind.ordinary → 10 ≤ F.deg y := fun y hy hk =>
    hD _ (hC.complete_ord y hk (hle y hy)).2
  by_cases hall : ∀ y ∈ Z, F.kind y = FKind.ordinary
  · -- purely ordinary
    by_cases hZ0 : Z = 0
    · exact Or.inl hZ0
    right; right
    have hcen : ∀ y ∈ Z, F.kind y = FKind.ordinary ∧ IsCensusPt97 rep y := fun y hy =>
      ⟨hall y hy, (hC.complete_ord y (hall y hy) (hle y hy)).1⟩
    set t := (Z.map F.deg).sort (· ≤ ·) with ht
    have htZ : (t : Multiset ℕ) = Z.map F.deg := Multiset.sort_eq _ _
    have htmem : ∀ x ∈ t, x ∈ ordDegs ∧ 1 ≤ x ∧ 0 < x := by
      intro x hx
      rw [ht, Multiset.mem_sort] at hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      have h1 := (hC.complete_ord y (hall y hy) (hle y hy)).2
      have h2 := hD _ h1
      exact ⟨h1, by omega, by omega⟩
    have htsum : t.sum = F.divDeg Z := by
      unfold F2Model.divDeg
      rw [← htZ, Multiset.sum_coe]
    have hlen : t.length ≤ t.sum := length_le_sum t fun x hx => (htmem x hx).2.1
    have hmem := mem_sortedLists _ 22 1 22 t (Multiset.pairwise_sort _ _) htmem (by omega)
      (by omega)
    rcases hT t hmem with hnil | ⟨r, hr, hrt⟩
    · exfalso
      apply hZ0
      have : Z.map F.deg = 0 := by rw [← htZ, hnil]; rfl
      exact Multiset.map_eq_zero.1 this
    · exact hS.recs r hr Z hcen (by rw [hrt, htZ])
  · -- a supersingular point: then it is the only point
    push Not at hall
    obtain ⟨y0, hy0, hk0⟩ := hall
    obtain ⟨hs0, hd0⟩ := hnon y0 hk0 (hZ y0 hy0) (hle y0 hy0)
    obtain ⟨Z', rfl⟩ := Multiset.exists_cons_of_mem hy0
    have hdeg' : F.deg y0 + F.divDeg Z' ≤ 22 := by
      have := hdeg
      simp only [F2Model.divDeg, Multiset.map_cons, Multiset.sum_cons] at this ⊢
      exact this
    have hZ' : Z' = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have hyZ : y ∈ y0 ::ₘ Z' := Multiset.mem_cons_of_mem hy
      have hy10 : 10 ≤ F.deg y := by
        by_cases hk : F.kind y = FKind.ordinary
        · exact hord10 y hyZ hk
        · have := (hnon y hk (hZ y hyZ) (hle y hyZ)).2; omega
      have : F.deg y ≤ F.divDeg Z' := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)
      omega
    subst hZ'
    exact Or.inr (Or.inl ⟨y0, hs0, hd0, rfl⟩)

end Coverage

/-- **`hecke_sieve` at `97`** for the real model. -/
theorem hecke_sieve_97 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 97} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census97Link F rep) (hS : Records97 F H rep) {d : ℕ} (hd : IsLocal d 97)
    (w : PointOfOrder d 97) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 97 ((toLocalModel X F R E).Z w) := by
  have hdd : d ∈ degs 97 := mem_degs hd
  rw [degs_97] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage97 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) (by omega)
  show R.Zsub w = 0 ∨ (16 ≤ d ∧ d ≤ 22) ∧ IsOne ((toLocalModel X F R E).SS 97 16) (R.Zsub w)
  rcases hcov with h0 | ⟨y, hk, hy, h1⟩ | ⟨α, a, q, hα, ha, hq, hnp⟩
  · exact Or.inl (RedModel.Zsub_zero (R := R) w h0)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 16 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr ⟨by omega, x, ⟨?_, ?_⟩, hZ⟩
    · show toKind (F.kind x.val) = Kind.supersingular
      rw [hx, hk]; rfl
    · show F.deg x.val = 16
      rw [hx, hy]
  · obtain ⟨hqp, hq2, -, hq7⟩ := mem_357 hq
    exact absurd (hH.hecke_97 w α a q hα ha hqp hq2 (by omega)) hnp

end Paper57.Stage2.Sieve
