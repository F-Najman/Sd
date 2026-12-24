import Paper57.Stage2.Sieve.Sieve43
import Paper57.Stage2.Sieve.Level37Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `37` (`d ∈ {9, 11}`)

Paper: `sections/05_local.tex` (`prop:sieve`; Table 7 rows `37 | O₆, O₉, SS₉ | 9, 11` and
`37 | two orbits of O₁₀ | 11`), `sections/06_exceptions.tex` (`prop:37`).

At `37` (`Δ(37)` of order `18`) the closed points of `X₁(37)_{𝔽₂}` of degree `≤ 11` other than the
`𝔽₂`-rational cusps are the ordinary points of degrees `6, 7, 9, 10, 11` and the supersingular point
`SS₉` (the non-rational cusps have degree `18`). All have degree `≥ 6`, so a reduction `Z` of degree
`≤ 11` is `0` or a single closed point. The sieve (`α = σ - 1`, `q = 3`) excludes every ordinary
point outside the orbits of the sources `1` (`O₆`), `5` (`O₉`), `12`, `13` (the two orbits of `O₁₀`),
which are exactly the exceptions of the archive (`audit11/certify_audit.py:48`).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level37

/-- `y` is a census point at `37`. -/
def IsCensusPt37 {F : F2Model} (rep : ℕ → F.Pt 37) (y : F.Pt 37) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 37 ∧ y = F.dia a (rep i)

/-- `y` is in the `Δ(37)`-orbit of source `i`. -/
def InOrbit37 {F : F2Model} (rep : ℕ → F.Pt 37) (i : ℕ) (y : F.Pt 37) : Prop :=
  ∃ a, Nat.Coprime a 37 ∧ y = F.dia a (rep i)

/-- (M/F) The census at `37` in degree `≤ 11`. -/
structure Census37Link (F : F2Model) (E : ExcSets F) (rep : ℕ → F.Pt 37) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ nSrc → F.deg (rep i) = srcDeg blocks i
  /-- (M) the diamond operators preserve degree -/
  deg_dia : ∀ a, Nat.Coprime a 37 → ∀ y : F.Pt 37, F.deg (F.dia a y) = F.deg y
  /-- (M/F) ordinary census in degree `≤ 11` -/
  complete_ord : ∀ y : F.Pt 37, F.kind y = FKind.ordinary → F.deg y ≤ 11 →
    IsCensusPt37 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `37` in degree `≤ 11` (only `SS₉`) -/
  complete_non : ∀ y : F.Pt 37, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 11 → (toKind (F.kind y), F.deg y) ∈ table5Types 37
  /-- (M/F) the orbit of source `1` (3 points of degree 6 fixed by `⟨8⟩`) lies in `O₆` -/
  o6_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 1) ∈ E.O6_37
  /-- (M/F) the orbit of source `5` (2 points of degree 9 fixed by `⟨4⟩`) lies in `O₉` -/
  o9_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 5) ∈ E.O9_37
  /-- (M/F) the orbit of source `13` (9 points of degree 10 fixed by `⟨6⟩`) lies in `O₁₀a` -/
  o10a_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 13) ∈ E.O10a_37
  /-- (M/F) the orbit of source `12` (the reductions of the degree-10 points of the explicit point
  of order 37 of Section 3, `audit11/stabilizers.log`: `AUDIT37_DECIC_WITNESS_MATCH source=12`) lies
  in `O₁₀b` -/
  o10b_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 12) ∈ E.O10b_37

/-- (F) + (M) The records of the sieve at `37`: one ordinary point outside the orbits of the sources
`1, 5, 12, 13`: `(σ - 1) A₃ x` is not principal (`audit11/certify_audit.py:47-50`: the exceptions
are exactly `(1,6,3), (5,9,2), (12,10,18), (13,10,9)`, all other results NONPRINCIPAL with full
rank; `audit11/independent_matrices.json`: 21 matrices of rank 117; `audit11/final_result.json`:
25 ordinary orbits, 21 Hecke exclusions). The archive computed one representative per orbit; the
statement for all translates uses that `A_q` commutes with the diamond operators and that
principality is invariant under them. -/
structure Records37 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 37) : Prop where
  single : ∀ y : F.Pt 37, F.kind y = FKind.ordinary → IsCensusPt37 rep y → F.deg y ≤ 11 →
    ¬ InOrbit37 rep 1 y → ¬ InOrbit37 rep 5 y → ¬ InOrbit37 rep 12 y → ¬ InOrbit37 rep 13 y →
    ∃ a, Nat.Coprime a 37 ∧ ¬ H.Principal (H.sieveDiv a 3 {y})

/-- The finite checks at `37`. -/
lemma Level37.check : ordDegs.all (fun k => decide (6 ≤ k)) = true ∧
    srcDeg blocks 1 = 6 ∧ srcDeg blocks 5 = 9 ∧ srcDeg blocks 12 = 10 ∧ srcDeg blocks 13 = 10 ∧
    13 ≤ nSrc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma table5Types_37 : table5Types 37 = [(Kind.supersingular, 9)] := by decide

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 37}

/-- **Coverage at `37`.** -/
theorem coverage37 (hC : Census37Link F E rep) (hS : Records37 F H rep)
    (Z : Multiset (F.Pt 37)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 11) :
    Z = 0 ∨ (∃ y ∈ E.O6_37, F.deg y = 6 ∧ Z = {y}) ∨ (∃ y ∈ E.O9_37, F.deg y = 9 ∧ Z = {y}) ∨
      (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 9 ∧ Z = {y}) ∨
      (∃ y ∈ E.O10a_37, F.deg y = 10 ∧ Z = {y}) ∨ (∃ y ∈ E.O10b_37, F.deg y = 10 ∧ Z = {y}) ∨
      ∃ a, Nat.Coprime a 37 ∧ ¬ H.Principal (H.sieveDiv a 3 Z) := by
  obtain ⟨hD6, h1, h5, h12, h13, hn⟩ := Level37.check
  simp only [List.all_eq_true, decide_eq_true_eq] at hD6
  have hle : ∀ y ∈ Z, F.deg y ≤ 11 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  -- every point: ordinary of degree ≥ 6, or `SS₉`
  have hpt : ∀ y ∈ Z, (F.kind y = FKind.ordinary ∧ 6 ≤ F.deg y) ∨
      (F.kind y = FKind.supersingular ∧ F.deg y = 9) := by
    intro y hy
    cases hk : F.kind y with
    | ordinary => exact Or.inl ⟨rfl, hD6 _ (hC.complete_ord y hk (hle y hy)).2⟩
    | supersingular =>
      have := hC.complete_non y (Or.inl hk) (hle y hy)
      rw [table5Types_37, hk] at this
      simp [toKind] at this
      exact Or.inr ⟨rfl, this⟩
    | ratCusp => exact absurd hk (hZ y hy)
    | nonRatCusp =>
      have := hC.complete_non y (Or.inr hk) (hle y hy)
      rw [table5Types_37, hk] at this
      simp [toKind] at this
  have hcard : Multiset.card Z * 6 ≤ 11 := by
    have h := Multiset.card_nsmul_le_sum (s := Z.map F.deg) (a := 6) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      rcases hpt y hy with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
    rw [Multiset.card_map, smul_eq_mul] at h
    unfold F2Model.divDeg at hdeg
    omega
  rcases (show Multiset.card Z = 0 ∨ Multiset.card Z = 1 by omega) with hc | hc
  · exact Or.inl (Multiset.card_eq_zero.1 hc)
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 hc
  have hy := Multiset.mem_singleton_self y
  have hyd := hle y hy
  rcases hpt y hy with ⟨hk, -⟩ | ⟨hk, h9⟩
  · have hyc := (hC.complete_ord y hk hyd).1
    have hod : ∀ i, 1 ≤ i → i ≤ nSrc → InOrbit37 rep i y → F.deg y = srcDeg blocks i := by
      rintro i hi1 hi2 ⟨a, ha, hya⟩
      rw [hya, hC.deg_dia a ha, hC.rep_deg i hi1 hi2]
    by_cases o1 : InOrbit37 rep 1 y
    · have hd := hod 1 le_rfl (by omega) o1
      obtain ⟨a, ha, hya⟩ := o1
      exact Or.inr (Or.inl ⟨y, hya ▸ hC.o6_orbit a ha, by rw [hd, h1], rfl⟩)
    by_cases o5 : InOrbit37 rep 5 y
    · have hd := hod 5 (by norm_num) (by omega) o5
      obtain ⟨a, ha, hya⟩ := o5
      exact Or.inr (Or.inr (Or.inl ⟨y, hya ▸ hC.o9_orbit a ha, by rw [hd, h5], rfl⟩))
    by_cases o13 : InOrbit37 rep 13 y
    · have hd := hod 13 (by norm_num) hn o13
      obtain ⟨a, ha, hya⟩ := o13
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hya ▸ hC.o10a_orbit a ha, by rw [hd, h13],
        rfl⟩))))
    by_cases o12 : InOrbit37 rep 12 y
    · have hd := hod 12 (by norm_num) (by omega) o12
      obtain ⟨a, ha, hya⟩ := o12
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hya ▸ hC.o10b_orbit a ha,
        by rw [hd, h12], rfl⟩)))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hS.single y hk hyc hyd o1 o5 o12 o13))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hk, h9, rfl⟩)))

end Coverage

/-- **`hecke_sieve` at `37`** for the real model. -/
theorem hecke_sieve_37 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 37} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census37Link F E rep) (hS : Records37 F H rep) {d : ℕ} (hd : IsLocal d 37)
    (w : PointOfOrder d 37) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 37 ((toLocalModel X F R E).Z w) := by
  have hdd : d = 9 ∨ d = 11 := (range_37_0 d).1 ⟨hd, Nat.zero_le _⟩
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage37 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w)
    (by omega)
  set M := toLocalModel X F R E with hM
  show R.Zsub w = 0 ∨ (((d = 9 ∨ d = 11) ∧ (IsOne M.O6_37 (R.Zsub w) ∨ IsOne M.O9_37 (R.Zsub w) ∨
      IsOne (M.SS 37 9) (R.Zsub w))) ∨
    (d = 11 ∧ (IsOne M.O10a_37 (R.Zsub w) ∨ IsOne M.O10b_37 (R.Zsub w))))
  rcases hcov with h0 | ⟨y, hyE, hy, h1⟩ | ⟨y, hyE, hy, h1⟩ | ⟨y, hk, hy, h1⟩ | ⟨y, hyE, hy, h1⟩ |
      ⟨y, hyE, hy, h1⟩ | ⟨a, ha, hnp⟩
  · exact Or.inl (RedModel.Zsub_zero (R := R) w h0)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    exact Or.inr (Or.inl ⟨hdd, Or.inl ⟨x, show x.val ∈ E.O6_37 by rw [hx]; exact hyE, hZ⟩⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    exact Or.inr (Or.inl ⟨hdd, Or.inr (Or.inl ⟨x, show x.val ∈ E.O9_37 by rw [hx]; exact hyE,
      hZ⟩)⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    refine Or.inr (Or.inl ⟨hdd, Or.inr (Or.inr ⟨x, ⟨?_, ?_⟩, hZ⟩)⟩)
    · show toKind (F.kind x.val) = Kind.supersingular
      rw [hx, hk]; rfl
    · show F.deg x.val = 9
      rw [hx, hy]
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 10 := by rw [h1]; simp [F2Model.divDeg, hy]
    exact Or.inr (Or.inr ⟨by omega, Or.inl ⟨x, show x.val ∈ E.O10a_37 by rw [hx]; exact hyE, hZ⟩⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 10 := by rw [h1]; simp [F2Model.divDeg, hy]
    exact Or.inr (Or.inr ⟨by omega, Or.inr ⟨x, show x.val ∈ E.O10b_37 by rw [hx]; exact hyE, hZ⟩⟩)
  · exact absurd (hH.hecke_dia w a 3 (by decide) (by decide) (by decide) (by decide) ha
      Nat.prime_three (by decide) (by decide)) hnp

end Paper57.Stage2.Sieve
