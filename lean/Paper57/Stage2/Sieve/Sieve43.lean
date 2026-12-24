import Paper57.Stage2.Sieve.Sieve41
import Paper57.Stage2.Sieve.Level43Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `43`

Paper: `sections/05_local.tex` (`α = σ - 1`; `prop:sieve`, the example of the non-rational cusps at
`43`; Table 7 rows `43 | O₁₂ | 13, 16` and `43 | O₁₄, O₁₅, SS₁₄, 2SS₇, 2NC₇, SS₇+NC₇ | 16`),
`sections/06_exceptions.tex` (`prop:43`).

At `43` (`Δ(43)` of order `21`) the closed points of degree `≤ 16` off the `𝔽₂`-rational cusps are
the ordinary points (degrees `8, …, 16`), `SS₇` (`3` points, one orbit), `SS₁₄` (`4` points) and
`NC₇` (`3` points, one orbit). A reduction `Z` of degree `≤ 16` is `0`; one `SS₇` or one `NC₇`
(excluded with `(⟨3⟩ - 1) A₃`: `audit11/supersingular43.log`, `degree13/cusp43.log`); a Table 7
divisor `SS₁₄`, `2SS₇`, `2NC₇`, `SS₇ + NC₇`; one ordinary point (excluded unless it lies in the
orbit of source `29` (`O₁₂`), `91` (`O₁₄`), `207` or `221` (`O₁₅`)); two ordinary points of degree
`8`; or one ordinary point of degree `8, 9` plus one `SS₇` or `NC₇` (excluded with `α = σ³ - 1`,
which kills `SS₇` and `NC₇`).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level43

/-- `y` is a census point at `43`. -/
def IsCensusPt43 {F : F2Model} (rep : ℕ → F.Pt 43) (y : F.Pt 43) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 43 ∧ y = F.dia a (rep i)

/-- `y` is in the `Δ(43)`-orbit of source `i`. -/
def InOrbit43 {F : F2Model} (rep : ℕ → F.Pt 43) (i : ℕ) (y : F.Pt 43) : Prop :=
  ∃ a, Nat.Coprime a 43 ∧ y = F.dia a (rep i)

/-- (M/F) The census at `43` and the facts on the diamond action used there. -/
structure Census43Link (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 43) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ nSrc → F.deg (rep i) = srcDeg blocks i
  /-- (M) the diamond operators preserve degree -/
  deg_dia : ∀ a, Nat.Coprime a 43 → ∀ y : F.Pt 43, F.deg (F.dia a y) = F.deg y
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt43 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `43` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 43, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 43
  /-- (M/F) the three points `SS₇` and the three points `NC₇` each form one `Δ(43)`-orbit, so `σ³`
  fixes them for a generator `σ` -/
  cube_fixed : ∀ y : F.Pt 43, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y = 7 → ∀ a, IsDiamondOrder 43 a 21 → (F.dia a)^[3] y = y
  /-- (M) `A_q` commutes with the diamond operators -/
  A_dia : ∀ a, Nat.Coprime a 43 → ∀ (q : ℕ) (B : F.Div 43),
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M/F) the orbit of source `29` lies in `O₁₂` -/
  o12_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 29) ∈ E.O12_43
  /-- (M/F) the orbit of source `91` lies in `O₁₄` -/
  o14_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 91) ∈ E.O14_43
  /-- (M/F) the orbits of sources `207` and `221` lie in `O₁₅` -/
  o15_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 207) ∈ E.O15_43 ∧ F.dia a (rep 221) ∈ E.O15_43

/-- (F) The records of the sieve at `43`.

Category (F) + (M): the archive computed one representative per `Δ(p)`-orbit of points (and per
relative position of a pair or triple); the statement for all translates also uses that `A_q`
commutes with the diamond operators and that principality is invariant under them (for the
non-rational cusps also the cusp formula of `lem:torsion` c)). The archive's `α` is written in its
`σ = ⟨r⟩⁻¹` (`r = DiamondRoot`), i.e. it is the stated `α` for the generator `a ≡ r⁻¹ (mod p)`,
which the existential `a` covers; where a field fixes the diamond operator (`(⟨2⟩ - 1)`, `(⟨3⟩ - 1)`),
the conversion is stated in that field's docstring. -/
structure Records43 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 43) : Prop where
  /-- (F) one ordinary point outside the four exceptional orbits: `(σ - 1) A₃ x` is not principal
  (`degree16/independent_rank_checks.json` entry 3: 402 matrices; exceptions
  `degree16/verify_coverage.py:28`) -/
  single : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → IsCensusPt43 rep y → F.deg y ≤ 16 →
    ¬ InOrbit43 rep 29 y → ¬ InOrbit43 rep 91 y → ¬ InOrbit43 rep 207 y → ¬ InOrbit43 rep 221 y →
    ∃ a, Nat.Coprime a 43 ∧ ¬ H.Principal (H.sieveDiv a 3 {y})
  /-- (F) two ordinary points of degree `8` (entry 4: 43 pair tasks) -/
  pair8 : ∀ y₁ y₂ : F.Pt 43, F.kind y₁ = FKind.ordinary → IsCensusPt43 rep y₁ → F.deg y₁ = 8 →
    F.kind y₂ = FKind.ordinary → IsCensusPt43 rep y₂ → F.deg y₂ = 8 →
    ∃ a, Nat.Coprime a 43 ∧ ¬ H.Principal (H.sieveDiv a 3 {y₁, y₂})
  /-- (F) the ordinary part of `O_k + SS₇`, `O_k + NC₇`, `k ∈ {8, 9}`, with `α = σ³ - 1`
  (entry 5: 7 matrices) -/
  mixed : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → IsCensusPt43 rep y → 8 ≤ F.deg y →
    F.deg y ≤ 9 → ∃ a, IsDiamondOrder 43 a 21 ∧
      ¬ H.Principal (H.alphaDiv a [(1, 3), (-1, 0)] 3 {y})
  /-- (F, with the `Δ(43)`-symmetry of the three points) one `SS₇`: `(⟨3⟩ - 1) A₃` is not principal
  (`audit11/supersingular43.log`, `a = 3`, `q = 3`; this native Magma check uses
  `DiamondOperator(X,3,·)`, i.e. `⟨3⟩` itself, so no conversion of the operator) -/
  ss7 : ∀ y : F.Pt 43, F.kind y = FKind.supersingular → F.deg y = 7 →
    ¬ H.Principal (H.sieveDiv 3 3 {y})
  /-- (F, with the symmetry and the cusp formula of `lem:torsion` c)) one `NC₇`:
  `(⟨3⟩ - 1) A₃ c = 2(2⟨3⟩c - ⟨9⟩c - c)` is not principal (`degree13/cusp43.log`) -/
  nc7 : ∀ y : F.Pt 43, F.kind y = FKind.nonRatCusp → F.deg y = 7 →
    ¬ H.Principal (H.sieveDiv 3 3 {y})

/-- The finite check at `43`. -/
lemma Level43.check : ordDegs.all (fun k => decide (8 ≤ k)) = true ∧
    (sortedLists ordDegs 16 1 16).all
      (fun t => t.isEmpty || t.length == 1 || t == [8, 8]) = true ∧
    srcDeg blocks 29 = 12 ∧ srcDeg blocks 91 = 14 ∧ srcDeg blocks 207 = 15 ∧
    srcDeg blocks 221 = 15 ∧ 221 ≤ nSrc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma table5Types_43 : table5Types 43 =
    [(Kind.supersingular, 7), (Kind.supersingular, 14), (Kind.nonRationalCusp, 7)] := by
  decide

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 43}

/-- The kinds of the non-ordinary points of degree `≤ 16` at `43`. -/
lemma nonord43 (hC : Census43Link F H E rep) (y : F.Pt 43) (h1 : F.kind y ≠ FKind.ordinary)
    (h2 : F.kind y ≠ FKind.ratCusp) (h3 : F.deg y ≤ 16) :
    (F.kind y = FKind.supersingular ∧ (F.deg y = 7 ∨ F.deg y = 14)) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 7) := by
  have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
    cases hk : F.kind y <;> simp_all
  have := hC.complete_non y hk h3
  rw [table5Types_43] at this
  rcases hk with hk | hk
  · rw [hk] at this; simp [toKind] at this; exact Or.inl ⟨hk, this⟩
  · rw [hk] at this; simp [toKind] at this; exact Or.inr ⟨hk, this⟩

/-- The Table 7 pairs of non-ordinary points at `43` (`2SS₇`, `2NC₇`, `SS₇ + NC₇`, in either
order). -/
def Pair7 (F : F2Model) (y₁ y₂ : F.Pt 43) : Prop :=
  F.deg y₁ = 7 ∧ F.deg y₂ = 7 ∧
    (F.kind y₁ = FKind.supersingular ∨ F.kind y₁ = FKind.nonRatCusp) ∧
    (F.kind y₂ = FKind.supersingular ∨ F.kind y₂ = FKind.nonRatCusp)

/-- **Coverage at `43`.** -/
theorem coverage43 (hC : Census43Link F H E rep) (hS : Records43 F H rep)
    (Z : Multiset (F.Pt 43)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 16) :
    Z = 0 ∨ (∃ y ∈ E.O12_43, F.deg y = 12 ∧ Z = {y}) ∨ (∃ y ∈ E.O14_43, F.deg y = 14 ∧ Z = {y}) ∨
      (∃ y ∈ E.O15_43, F.deg y = 15 ∧ Z = {y}) ∨
      (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 14 ∧ Z = {y}) ∨
      (∃ y₁ y₂, Pair7 F y₁ y₂ ∧ Z = {y₁, y₂}) ∨
      ∃ a α q, Nat.Coprime a 43 ∧ (α.map (·.1)).sum = 0 ∧ q ∈ [3, 5, 7] ∧
        ¬ H.Principal (H.alphaDiv a α q Z) := by
  obtain ⟨hD8, hT, h29, h91, h207, h221, hn⟩ := Level43.check
  simp only [List.all_eq_true, decide_eq_true_eq] at hD8
  simp only [List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hT
  have hle : ∀ y ∈ Z, F.deg y ≤ 16 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hord8 : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → F.deg y ≤ 16 → 8 ≤ F.deg y :=
    fun y hk hd => hD8 _ (hC.complete_ord y hk hd).2
  have hsv : ∀ (a : ℕ) (Y : Multiset (F.Pt 43)), Nat.Coprime a 43 →
      ¬ H.Principal (H.sieveDiv a 3 Y) →
      ∃ a α q, Nat.Coprime a 43 ∧ (α.map (·.1)).sum = 0 ∧ q ∈ [3, 5, 7] ∧
        ¬ H.Principal (H.alphaDiv a α q Y) := fun a Y ha h =>
    ⟨a, [(1, 1), (-1, 0)], 3, ha, by decide, by simp, by rwa [← HeckeF2.sieveDiv_eq_alphaDiv]⟩
  set Zo := Z.filter (fun y => F.kind y = FKind.ordinary) with hZo
  set Zn := Z.filter (fun y => ¬ F.kind y = FKind.ordinary) with hZn
  have hsplit : Z = Zo + Zn := (Multiset.filter_add_not _ Z).symm
  have hZoZ : ∀ y ∈ Zo, y ∈ Z ∧ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hZnZ : ∀ y ∈ Zn, y ∈ Z ∧ ¬ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hdegZ : F.divDeg Z = F.divDeg Zo + F.divDeg Zn := by
    conv_lhs => rw [hsplit]
    exact F2Model.divDeg_add _ _
  have hnonZn : ∀ y ∈ Zn, (F.kind y = FKind.supersingular ∧ (F.deg y = 7 ∨ F.deg y = 14)) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 7) := fun y hy =>
    nonord43 hC y (hZnZ y hy).2 (hZ y (hZnZ y hy).1) (hle y (hZnZ y hy).1)
  have hn7 : ∀ y ∈ Zn, 7 ≤ F.deg y := fun y hy => by
    rcases hnonZn y hy with ⟨-, h | h⟩ | ⟨-, h⟩ <;> omega
  have hcen : ∀ y ∈ Zo, F.kind y = FKind.ordinary ∧ IsCensusPt43 rep y := fun y hy =>
    ⟨(hZoZ y hy).2, (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).1⟩
  by_cases hZo0 : Zo = 0
  · -- no ordinary point
    rw [hZo0, zero_add] at hsplit
    by_cases hZn0 : Zn = 0
    · left; rw [hsplit, hZn0]
    have hcard : Multiset.card Zn * 7 ≤ 16 := by
      have h := Multiset.card_nsmul_le_sum (s := Zn.map F.deg) (a := 7) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hn7 y hy)
      rw [Multiset.card_map, smul_eq_mul] at h
      unfold F2Model.divDeg at hdegZ hdeg
      omega
    have hpos := Multiset.card_pos.2 hZn0
    rcases (show Multiset.card Zn = 1 ∨ Multiset.card Zn = 2 by omega) with hc | hc
    · obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 hc
      have hyZ : y ∈ Zn := by rw [hy]; exact Multiset.mem_singleton_self y
      rw [hy] at hsplit
      subst hsplit
      rcases hnonZn y hyZ with ⟨hk, h7 | h14⟩ | ⟨hk, h7⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsv 3 _ (by decide)
          (hS.ss7 y hk h7)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hk, h14, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsv 3 _ (by decide)
          (hS.nc7 y hk h7)))))))
    · obtain ⟨y₁, y₂, hy⟩ := Multiset.card_eq_two.1 hc
      have h1 : y₁ ∈ Zn := by rw [hy]; simp
      have h2 : y₂ ∈ Zn := by rw [hy]; simp
      have hsum : F.deg y₁ + F.deg y₂ ≤ 16 := by
        have : F.divDeg Zn = F.deg y₁ + F.deg y₂ := by rw [hy]; simp [F2Model.divDeg]
        omega
      have k1 := hnonZn y₁ h1
      have k2 := hnonZn y₂ h2
      have d1 : F.deg y₁ = 7 := by rcases k1 with ⟨-, h | h⟩ | ⟨-, h⟩ <;> [omega; (have := hn7 y₂ h2; omega); omega]
      have d2 : F.deg y₂ = 7 := by rcases k2 with ⟨-, h | h⟩ | ⟨-, h⟩ <;> [omega; (have := hn7 y₁ h1; omega); omega]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y₁, y₂, ⟨d1, d2, ?_, ?_⟩, ?_⟩)))))
      · rcases k1 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      · rcases k2 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      · rw [hsplit, hy]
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
  have hR6 : ∀ P : Prop, P → (Z = 0 ∨ (∃ y ∈ E.O12_43, F.deg y = 12 ∧ Z = {y}) ∨
      (∃ y ∈ E.O14_43, F.deg y = 14 ∧ Z = {y}) ∨ (∃ y ∈ E.O15_43, F.deg y = 15 ∧ Z = {y}) ∨
      (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 14 ∧ Z = {y}) ∨
      (∃ y₁ y₂, Pair7 F y₁ y₂ ∧ Z = {y₁, y₂}) ∨ P) := fun P h =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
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
      have hodeg : ∀ i, 1 ≤ i → i ≤ nSrc → InOrbit43 rep i x → F.deg x = srcDeg blocks i := by
        rintro i hi1 hi2 ⟨a, ha, hxa⟩
        rw [hxa, hC.deg_dia a ha, hC.rep_deg i hi1 hi2]
      by_cases o29 : InOrbit43 rep 29 x
      · have hdx := hodeg 29 (by norm_num) (by omega) o29
        obtain ⟨a, ha, hxa⟩ := o29
        exact Or.inr (Or.inl ⟨x, hxa ▸ hC.o12_orbit a ha, by rw [hdx, h29], hZx⟩)
      by_cases o91 : InOrbit43 rep 91 x
      · have hdx := hodeg 91 (by norm_num) (by omega) o91
        obtain ⟨a, ha, hxa⟩ := o91
        exact Or.inr (Or.inr (Or.inl ⟨x, hxa ▸ hC.o14_orbit a ha, by rw [hdx, h91], hZx⟩))
      by_cases o207 : InOrbit43 rep 207 x
      · have hdx := hodeg 207 (by norm_num) (by omega) o207
        obtain ⟨a, ha, hxa⟩ := o207
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxa ▸ (hC.o15_orbit a ha).1, by rw [hdx, h207],
          hZx⟩)))
      by_cases o221 : InOrbit43 rep 221 x
      · have hdx := hodeg 221 (by norm_num) (by omega) o221
        obtain ⟨a, ha, hxa⟩ := o221
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxa ▸ (hC.o15_orbit a ha).2, by rw [hdx, h221],
          hZx⟩)))
      apply hR6
      obtain ⟨a, ha, hnp⟩ := hS.single x hxk hxc hxd o29 o91 o207 o221
      rw [hZx]
      exact hsv a _ ha hnp
    · -- `O_k + SS₇` or `O_k + NC₇`
      apply hR6
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
      have hZnd : F.deg y0 ≤ F.divDeg Zn :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
      have := hn7 y0 hy0
      have hx8 := hord8 x hxk hxd
      have h7 : ∀ y ∈ Zn, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) ∧
          F.deg y = 7 := by
        intro y hy
        have : F.deg y ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)
        rcases hnonZn y hy with ⟨hk, h | h⟩ | ⟨hk, h⟩
        · exact ⟨Or.inl hk, h⟩
        · omega
        · exact ⟨Or.inr hk, h⟩
      obtain ⟨a, ha, hnp⟩ := hS.mixed x hxk hxc hx8 (by omega)
      have hcop := coprime_of_diamondOrder (by decide : Nat.Prime 43) ha
      refine ⟨a, [(1, 3), (-1, 0)], 3, hcop, by decide, by simp, ?_⟩
      rw [hsplit, alphaDiv_add, alphaDiv_pow_fixed H a 3 3 Zn
        (fun y hy => hC.cube_fixed y (h7 y hy).1 (h7 y hy).2 a ha) (hC.A_dia a hcop 3), add_zero, hx]
      exact hnp
  · -- two ordinary points of degree 8, nothing else
    apply hR6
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
      have := hn7 y0 hy0
      omega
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
    rw [hsplit, hZn0, add_zero, hxy]
    obtain ⟨a, ha, hnp⟩ := hS.pair8 x y (hcen x hxZ).1 (hcen x hxZ).2 hdx.1 (hcen y hyZ).1
      (hcen y hyZ).2 hdx.2
    exact hsv a _ ha hnp

end Coverage

/-- **`hecke_sieve` at `43`** for the real model. -/
theorem hecke_sieve_43 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 43} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census43Link F H E rep) (hS : Records43 F H rep) {d : ℕ} (hd : IsLocal d 43)
    (w : PointOfOrder d 43) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 43 ((toLocalModel X F R E).Z w) := by
  have hdd : d ∈ degs 43 := mem_degs hd
  rw [degs_43] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage43 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) (by omega)
  set M := toLocalModel X F R E with hM
  show R.Zsub w = 0 ∨ ((d = 13 ∨ d = 16) ∧ IsOne M.O12_43 (R.Zsub w)) ∨
    (d = 16 ∧ (IsOne M.O14_43 (R.Zsub w) ∨ IsOne M.O15_43 (R.Zsub w) ∨
      IsOne (M.SS 43 14) (R.Zsub w) ∨ IsPair (M.SS 43 7) (M.SS 43 7) (R.Zsub w) ∨
      IsPair (M.NC 43 7) (M.NC 43 7) (R.Zsub w) ∨ IsPair (M.SS 43 7) (M.NC 43 7) (R.Zsub w)))
  rcases hcov with h0 | ⟨y, hyE, hy, h1⟩ | ⟨y, hyE, hy, h1⟩ | ⟨y, hyE, hy, h1⟩ | ⟨y, hk, hy, h1⟩ |
      ⟨y₁, y₂, ⟨d1, d2, k1, k2⟩, h2⟩ | ⟨a, α, q, ha, hα, hq, hnp⟩
  · exact Or.inl (RedModel.Zsub_zero (R := R) w h0)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 12 := by rw [h1]; simp [F2Model.divDeg, hy]
    exact Or.inr (Or.inl ⟨by omega, x, show x.val ∈ E.O12_43 by rw [hx]; exact hyE, hZ⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 14 := by rw [h1]; simp [F2Model.divDeg, hy]
    exact Or.inr (Or.inr ⟨by omega, Or.inl ⟨x, show x.val ∈ E.O14_43 by rw [hx]; exact hyE, hZ⟩⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 15 := by rw [h1]; simp [F2Model.divDeg, hy]
    exact Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨x, show x.val ∈ E.O15_43 by rw [hx]; exact hyE,
      hZ⟩)⟩)
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    have : F.divDeg (R.Zfull w) = 14 := by rw [h1]; simp [F2Model.divDeg, hy]
    refine Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨x, ⟨?_, ?_⟩, hZ⟩))⟩)
    · show toKind (F.kind x.val) = Kind.supersingular
      rw [hx, hk]; rfl
    · show F.deg x.val = 14
      rw [hx, hy]
  · obtain ⟨x₁, x₂, hx₁, hx₂, hZ⟩ := RedModel.Zsub_pair (R := R) w h2
    have : F.divDeg (R.Zfull w) = 14 := by rw [h2]; simp [F2Model.divDeg, d1, d2]
    have hd16 : d = 16 := by omega
    have m1 : ∀ k, F.kind y₁ = k → M.kind x₁ = toKind k ∧ M.deg x₁ = 7 := fun k hk =>
      ⟨show toKind (F.kind x₁.val) = toKind k by rw [hx₁, hk], show F.deg x₁.val = 7 by rw [hx₁, d1]⟩
    have m2 : ∀ k, F.kind y₂ = k → M.kind x₂ = toKind k ∧ M.deg x₂ = 7 := fun k hk =>
      ⟨show toKind (F.kind x₂.val) = toKind k by rw [hx₂, hk], show F.deg x₂.val = 7 by rw [hx₂, d2]⟩
    refine Or.inr (Or.inr ⟨hd16, Or.inr (Or.inr (Or.inr ?_))⟩)
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
    · exact Or.inl ⟨x₁, m1 _ k1, x₂, m2 _ k2, hZ⟩
    · exact Or.inr (Or.inr ⟨x₁, m1 _ k1, x₂, m2 _ k2, hZ⟩)
    · exact Or.inr (Or.inr ⟨x₂, m2 _ k2, x₁, m1 _ k1, by rw [hZ, Multiset.pair_comm]; rfl⟩)
    · exact Or.inr (Or.inl ⟨x₁, m1 _ k1, x₂, m2 _ k2, hZ⟩)
  · obtain ⟨hqp, hq2, -, hq7⟩ := mem_357 hq
    exact absurd (hH.hecke_aug0 w a α q (by decide) (by decide) (by decide) (by decide) ha hα hqp
      hq2 (by omega)) hnp

end Paper57.Stage2.Sieve
