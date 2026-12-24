import Paper57.Stage2.Sieve.Sieve43
import Paper57.Stage2.Sieve.Level113Data

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `113` (`d = 22`)

Paper: `sections/05_local.tex` (Table 7 rows `113 | sums of SS₇, NC₁₄ | 22` and
`113 | O₈, 2O₈, O₈+SS₇, O₈+NC₁₄ | 22`), `sections/06_exceptions.tex` (`prop:113`: `O₈` denotes one of
the `7` ordinary closed points of degree `8` fixed by `⟨40⟩`; "the other `28` ordinary closed points
of degree `8`, alone or together with non-ordinary points, are excluded by `prop:sieve`").

The census at `113` (degree `≤ 22`): ordinary points of degrees `8, 11, …, 22`, with the degree-`8`
points forming two orbits, of the sources `2` (exceptional, `7` points) and `3` (generic, `28`
points); `SS₇` (`4` points) and `NC₁₄` (`4` points). The archive excludes by the sieve every
reduction with an ordinary point except those of Table 7 and **generic `O₈ + SS₇`**, for which the
`⟨2⟩ - 1` sieve (`degree22/ordinary8_delta2_sieve.py`) did not verify
(`degree22/verify_o8_delta2.log`: `AssertionError`), and the ledger
(`degree22/support_coverage.json`, case 351) uses instead the `H₂`-invariance argument ("forced H2
invariance of rational cusp complement of odd degree7, impossible"). This configuration is the
disjunct `GenericO8SS7` of `coverage113`, and `hecke_sieve_113` takes its exclusion as a separate
input (`NoGenericO8SS7`, category (O)).
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Level113

/-- `y` is a census point at `113`. -/
def IsCensusPt113 {F : F2Model} (rep : ℕ → F.Pt 113) (y : F.Pt 113) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 113 ∧ y = F.dia a (rep i)

/-- `y` is in the `Δ(113)`-orbit of source `i`. -/
def InOrbit113 {F : F2Model} (rep : ℕ → F.Pt 113) (i : ℕ) (y : F.Pt 113) : Prop :=
  ∃ a, Nat.Coprime a 113 ∧ y = F.dia a (rep i)

/-- (M/F, O) The census at `113` and the facts on the diamond action used there. -/
structure Census113Link (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 113) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ nSrc → F.deg (rep i) = srcDeg blocks i
  /-- (M) the diamond operators preserve degree -/
  deg_dia : ∀ a, Nat.Coprime a 113 → ∀ y : F.Pt 113, F.deg (F.dia a y) = F.deg y
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 113, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt113 rep y ∧ F.deg y ∈ ordDegs
  /-- (M/F) Table 5 at `113` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 113, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 113
  /-- (O) `lem:frob2`: `⟨2⟩` fixes the supersingular points and the non-rational cusps -/
  frob2 : ∀ y : F.Pt 113, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.dia 2 y = y
  /-- (M) `A_q` commutes with the diamond operators -/
  A_dia : ∀ a, Nat.Coprime a 113 → ∀ (q : ℕ) (B : F.Div 113),
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M/F) the exceptional orbit (of source `2`, `7` closed points) is fixed by `σ⁷` for a
  generator `σ` of `Δ(113)` (its stabiliser has order `8`) -/
  exc_fix : ∀ a, IsDiamondOrder 113 a 56 → ∀ b, Nat.Coprime b 113 →
    (F.dia a)^[7] (F.dia b (rep 2)) = F.dia b (rep 2)
  /-- (M/F) the orbit of source `2` lies in `O₈` (the `7` closed points fixed by `⟨40⟩`) -/
  o8_orbit : ∀ a, Nat.Coprime a 113 → F.dia a (rep 2) ∈ E.O8_113

/-- (F) The records of the sieve at `113`.

Category (F) + (M): the archive computed one representative per `Δ(p)`-orbit of points (and per
relative position of a pair or triple); the statement for all translates also uses that `A_q`
commutes with the diamond operators and that principality is invariant under them (for the
non-rational cusps also the cusp formula of `lem:torsion` c)). The archive's `α` is written in its
`σ = ⟨r⟩⁻¹` (`r = DiamondRoot`), i.e. it is the stated `α` for the generator `a ≡ r⁻¹ (mod p)`,
which the existential `a` covers; where a field fixes the diamond operator (`(⟨2⟩ - 1)`, `(⟨3⟩ - 1)`),
the conversion is stated in that field's docstring. -/
structure Records113 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 113) : Prop where
  /-- (F) one ordinary point outside the exceptional orbit (`degree16/verify_coverage.py:28`, the
  ledger `degree22/support_coverage.json` cases 354–371) -/
  single : ∀ y : F.Pt 113, F.kind y = FKind.ordinary → IsCensusPt113 rep y → F.deg y ≤ 22 →
    ¬ InOrbit113 rep 2 y → ∃ a, Nat.Coprime a 113 ∧ ¬ H.Principal (H.sieveDiv a 3 {y})
  /-- (F) two ordinary points, not both in the exceptional orbit (`degree16/verify_coverage.py:39`:
  the only pair exceptions are pairs of source `2`; ledger cases 346–350, 355) -/
  pair : ∀ y₁ y₂ : F.Pt 113, F.kind y₁ = FKind.ordinary → IsCensusPt113 rep y₁ →
    F.kind y₂ = FKind.ordinary → IsCensusPt113 rep y₂ → F.deg y₁ + F.deg y₂ ≤ 22 →
    ¬ (InOrbit113 rep 2 y₁ ∧ InOrbit113 rep 2 y₂) →
    ∃ a, Nat.Coprime a 113 ∧ ¬ H.Principal (H.sieveDiv a 3 {y₁, y₂})
  /-- (F) + (M) the ordinary part of `O_k + SS₇`, `11 ≤ k ≤ 15`, with `α = ⟨2⟩ - 1` (ledger cases
  356–364, "delta2 ordinary obstruction; SS7 term fixed"). The archive computed `(⟨2⟩⁻¹ - 1) A₃ x`
  (its `σ`, the `DiamondMatrix` of `DiamondRoot = r`, acts as `⟨r⟩⁻¹` on points; `σ^{log_σ 2} - 1`, `mixed_new_sieve.py` line 66); the passage
  to `(⟨2⟩ - 1) A₃ x = -⟨2⟩((⟨2⟩⁻¹ - 1) A₃ x)` uses that principality is invariant under the diamond
  operators and under negation (M). -/
  d2 : ∀ y : F.Pt 113, F.kind y = FKind.ordinary → IsCensusPt113 rep y → 11 ≤ F.deg y →
    F.deg y ≤ 15 → ∃ q, q ∈ [3, 5, 7] ∧ ¬ H.Principal (H.sieveDiv 2 q {y})
  /-- (F) generic `O₈ + 2SS₇` (`degree22/generic113_mixed_verified.json`, 10 positions) -/
  gen2ss : ∀ x s₁ s₂ : F.Pt 113, InOrbit113 rep 3 x →
    F.kind s₁ = FKind.supersingular → F.deg s₁ = 7 → F.kind s₂ = FKind.supersingular →
    F.deg s₂ = 7 → ∃ a, Nat.Coprime a 113 ∧ ¬ H.Principal (H.sieveDiv a 3 {x, s₁, s₂})
  /-- (F) generic `O₈ + NC₁₄` (`degree22/generic113_mixed_verified.json`, 4 positions) -/
  genNC : ∀ x n : F.Pt 113, InOrbit113 rep 3 x → F.kind n = FKind.nonRatCusp → F.deg n = 14 →
    ∃ a, Nat.Coprime a 113 ∧ ¬ H.Principal (H.sieveDiv a 3 {x, n})
  /-- (F) the `SS₇`-pair part of exceptional `O₈ + 2SS₇` with `α = σ⁷ - 1`, which kills the
  exceptional `O₈` (`degree22/ss_pair113_sieve.py`, `degree22/local_coverage_verified.json`:
  `extra_SS_pair113_matrices = 3`) -/
  exc2ss : ∀ s₁ s₂ : F.Pt 113, F.kind s₁ = FKind.supersingular → F.deg s₁ = 7 →
    F.kind s₂ = FKind.supersingular → F.deg s₂ = 7 →
    ∃ a, IsDiamondOrder 113 a 56 ∧ ¬ H.Principal (H.alphaDiv a [(1, 7), (-1, 0)] 3 {s₁, s₂})

/-- The generic `O₈ + SS₇` configuration. -/
def GenericO8SS7 {F : F2Model} (rep : ℕ → F.Pt 113) (Z : Multiset (F.Pt 113)) : Prop :=
  ∃ x y, InOrbit113 rep 3 x ∧ F.kind y = FKind.supersingular ∧ F.deg y = 7 ∧ Z = {x, y}

/-- (O) + (F); no counterpart statement in the paper (the proof of `prop:113` attributes this
configuration to `prop:sieve`, which the archive does not support). Not a sieve argument: the
`H₂`-invariance argument of the ledger `degree22/support_coverage.json`, case 351, i.e. `lem:stab`
with the element of order `2` of `Δ(113)`, which fixes the generic `O₈` points ((F): orbit length 28)
and `SS₇` (`lem:frob2`), so `2 ∣ c = 7`. The statement: the reduction of the trace divisor of a
point of order `113` over a number field of degree `22` is not a generic `O₈` plus one `SS₇`. -/
def NoGenericO8SS7 {X : X1Model} {F : F2Model} (R : RedModel X F) (rep : ℕ → F.Pt 113) : Prop :=
  ∀ w : PointOfOrder 22 113, ¬ GenericO8SS7 rep (R.Zfull w)

/-- The finite checks at `113`. -/
lemma Level113.check : ordDegs.all (fun k => decide (8 ≤ k)) = true ∧
    (sortedLists ordDegs 22 1 22).all (fun t => decide (t.length ≤ 2)) = true ∧
    (List.range (nSrc + 1)).all (fun i => decide (srcDeg blocks i ≠ 8 ∨ i = 2 ∨ i = 3)) = true ∧
    srcDeg blocks 2 = 8 ∧ srcDeg blocks 3 = 8 ∧ 3 ≤ nSrc ∧
    ordDegs.all (fun k => decide (k = 8 ∨ 11 ≤ k)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma table5Types_113 : table5Types 113 =
    [(Kind.supersingular, 7), (Kind.nonRationalCusp, 14)] := by
  decide

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 113}

/-- **Coverage at `113`.** -/
theorem coverage113 (hC : Census113Link F H E rep) (hS : Records113 F H rep)
    (Z : Multiset (F.Pt 113)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ 22) :
    (∀ y ∈ Z, (toKind (F.kind y), F.deg y) ∈ table5Types 113) ∨
      (∃ y ∈ E.O8_113, Z = {y}) ∨
      (∃ y₁ ∈ E.O8_113, ∃ y₂ ∈ E.O8_113, Z = {y₁, y₂}) ∨
      (∃ y ∈ E.O8_113, ∃ s, F.kind s = FKind.supersingular ∧ F.deg s = 7 ∧ Z = {y, s}) ∨
      (∃ y ∈ E.O8_113, ∃ n, F.kind n = FKind.nonRatCusp ∧ F.deg n = 14 ∧ Z = {y, n}) ∨
      GenericO8SS7 rep Z ∨
      ∃ a α q, Nat.Coprime a 113 ∧ (α.map (·.1)).sum = 0 ∧ q ∈ [3, 5, 7] ∧
        ¬ H.Principal (H.alphaDiv a α q Z) := by
  obtain ⟨hD8, hT2, hsrc8, h2, h3, h3n, hD811⟩ := Level113.check
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at hD8 hT2 hsrc8 hD811
  have hle : ∀ y ∈ Z, F.deg y ≤ 22 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hnon : ∀ y : F.Pt 113, F.kind y ≠ FKind.ordinary → F.kind y ≠ FKind.ratCusp →
      F.deg y ≤ 22 → (F.kind y = FKind.supersingular ∧ F.deg y = 7) ∨
        (F.kind y = FKind.nonRatCusp ∧ F.deg y = 14) := by
    intro y h1 h2 h3
    have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
      cases hk : F.kind y with
      | ordinary => exact absurd hk h1
      | supersingular => exact Or.inl rfl
      | ratCusp => exact absurd hk h2
      | nonRatCusp => exact Or.inr rfl
    have := hC.complete_non y hk h3
    rw [table5Types_113] at this
    rcases hk with hk | hk
    · rw [hk] at this; simp [toKind] at this; exact Or.inl ⟨hk, this⟩
    · rw [hk] at this; simp [toKind] at this; exact Or.inr ⟨hk, this⟩
  have hsv : ∀ (a : ℕ) (Y : Multiset (F.Pt 113)), Nat.Coprime a 113 →
      ¬ H.Principal (H.sieveDiv a 3 Y) →
      ∃ a α q, Nat.Coprime a 113 ∧ (α.map (·.1)).sum = 0 ∧ q ∈ [3, 5, 7] ∧
        ¬ H.Principal (H.alphaDiv a α q Y) := fun a Y ha h =>
    ⟨a, [(1, 1), (-1, 0)], 3, ha, by decide, by simp, by rwa [← HeckeF2.sieveDiv_eq_alphaDiv]⟩
  have hR6 : ∀ P : Prop, P → ((∀ y ∈ Z, (toKind (F.kind y), F.deg y) ∈ table5Types 113) ∨
      (∃ y ∈ E.O8_113, Z = {y}) ∨ (∃ y₁ ∈ E.O8_113, ∃ y₂ ∈ E.O8_113, Z = {y₁, y₂}) ∨
      (∃ y ∈ E.O8_113, ∃ s, F.kind s = FKind.supersingular ∧ F.deg s = 7 ∧ Z = {y, s}) ∨
      (∃ y ∈ E.O8_113, ∃ n, F.kind n = FKind.nonRatCusp ∧ F.deg n = 14 ∧ Z = {y, n}) ∨
      GenericO8SS7 rep Z ∨ P) := fun P h =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hdeg8 : ∀ x : F.Pt 113, F.kind x = FKind.ordinary → F.deg x = 8 →
      InOrbit113 rep 2 x ∨ InOrbit113 rep 3 x := by
    intro x hk hd
    obtain ⟨⟨i, hi1, hi2, a, ha, rfl⟩, -⟩ := hC.complete_ord _ hk (by omega)
    rw [hC.deg_dia a ha, hC.rep_deg i hi1 hi2] at hd
    rcases hsrc8 i (by omega) with h | h | h
    · exact absurd hd h
    · subst h; exact Or.inl ⟨a, ha, rfl⟩
    · subst h; exact Or.inr ⟨a, ha, rfl⟩
  have horb2deg : ∀ x, InOrbit113 rep 2 x → F.deg x = 8 := by
    rintro x ⟨a, ha, rfl⟩
    rw [hC.deg_dia a ha, hC.rep_deg 2 (by norm_num) (by omega), h2]
  have horb3deg : ∀ x, InOrbit113 rep 3 x → F.deg x = 8 := by
    rintro x ⟨a, ha, rfl⟩
    rw [hC.deg_dia a ha, hC.rep_deg 3 (by norm_num) h3n, h3]
  set Zo := Z.filter (fun y => F.kind y = FKind.ordinary) with hZo
  set Zn := Z.filter (fun y => ¬ F.kind y = FKind.ordinary) with hZn
  have hsplit : Z = Zo + Zn := (Multiset.filter_add_not _ Z).symm
  have hZoZ : ∀ y ∈ Zo, y ∈ Z ∧ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hZnZ : ∀ y ∈ Zn, y ∈ Z ∧ ¬ F.kind y = FKind.ordinary := fun y hy => Multiset.mem_filter.1 hy
  have hdegZ : F.divDeg Z = F.divDeg Zo + F.divDeg Zn := by
    conv_lhs => rw [hsplit]
    exact F2Model.divDeg_add _ _
  have hnonZn : ∀ y ∈ Zn, (F.kind y = FKind.supersingular ∧ F.deg y = 7) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 14) := fun y hy =>
    hnon y (hZnZ y hy).2 (hZ y (hZnZ y hy).1) (hle y (hZnZ y hy).1)
  have hn7 : ∀ y ∈ Zn, 7 ≤ F.deg y := fun y hy => by
    rcases hnonZn y hy with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hcen : ∀ y ∈ Zo, F.kind y = FKind.ordinary ∧ IsCensusPt113 rep y := fun y hy =>
    ⟨(hZoZ y hy).2, (hC.complete_ord y (hZoZ y hy).2 (hle y (hZoZ y hy).1)).1⟩
  have hcardZn : Multiset.card Zn * 7 ≤ F.divDeg Zn := by
    have h := Multiset.card_nsmul_le_sum (s := Zn.map F.deg) (a := 7) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact hn7 y hy)
    rw [Multiset.card_map, smul_eq_mul] at h
    exact h
  by_cases hZo0 : Zo = 0
  · -- no ordinary point: a sum of Table 5 points
    left
    intro y hy
    have hy' : ¬ F.kind y = FKind.ordinary := by
      intro h
      have : y ∈ Zo := Multiset.mem_filter.2 ⟨hy, h⟩
      rw [hZo0] at this
      exact Multiset.notMem_zero _ this
    have hk : F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp := by
      have hr := hZ y hy
      cases hk : F.kind y with
      | ordinary => exact absurd hk hy'
      | supersingular => exact Or.inl rfl
      | ratCusp => exact absurd hk hr
      | nonRatCusp => exact Or.inr rfl
    exact hC.complete_non y hk (hle y hy)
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
  have hmem := mem_sortedLists _ 22 1 22 t (Multiset.pairwise_sort _ _) htmem (by omega) (by omega)
  have hl2 := hT2 t hmem
  have hcZo : Multiset.card Zo = t.length := by
    rw [← Multiset.card_map F.deg Zo, ← htZ, Multiset.coe_card]
  have htl : t.length ≠ 0 := fun h => htne (List.eq_nil_of_length_eq_zero h)
  rcases (show t.length = 1 ∨ t.length = 2 by omega) with h1 | h2'
  · -- one ordinary point `x`
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (hcZo.trans h1)
    have hxZo : x ∈ Zo := by rw [hx]; exact Multiset.mem_singleton_self x
    obtain ⟨hxk, hxc⟩ := hcen x hxZo
    have hxd : F.deg x ≤ 22 := hle x (hZoZ x hxZo).1
    have hdZo : F.divDeg Zo = F.deg x := by rw [hx]; simp [F2Model.divDeg]
    have hxk8 := hD811 _ (hC.complete_ord x hxk hxd).2
    by_cases hZn0 : Zn = 0
    · have hZx : Z = {x} := by rw [hsplit, hZn0, add_zero, hx]
      by_cases ho : InOrbit113 rep 2 x
      · obtain ⟨a, ha, hxa⟩ := ho
        exact Or.inr (Or.inl ⟨x, hxa ▸ hC.o8_orbit a ha, hZx⟩)
      · apply hR6
        obtain ⟨a, ha, hnp⟩ := hS.single x hxk hxc hxd ho
        rw [hZx]; exact hsv a _ ha hnp
    obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
    have hy07 := hn7 y0 hy0
    have hZnd : F.deg y0 ≤ F.divDeg Zn :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
    rcases hxk8 with hx8 | hx11
    · -- `x` of degree `8`: `Zn` is `SS₇`, `NC₁₄` or `2SS₇`
      have hcard : Multiset.card Zn ≤ 2 := by omega
      have hcpos := Multiset.card_pos.2 hZn0
      rcases (show Multiset.card Zn = 1 ∨ Multiset.card Zn = 2 by omega) with hc | hc
      · obtain ⟨s, hs⟩ := Multiset.card_eq_one.1 hc
        have hsZn : s ∈ Zn := by rw [hs]; exact Multiset.mem_singleton_self s
        have hZxs : Z = {x, s} := by
          rw [hsplit, hx, hs, Multiset.singleton_add]; rfl
        rcases hdeg8 x hxk hx8 with ho | ho
        · obtain ⟨a, ha, hxa⟩ := ho
          have hxE : x ∈ E.O8_113 := hxa ▸ hC.o8_orbit a ha
          rcases hnonZn s hsZn with ⟨hk, hd⟩ | ⟨hk, hd⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxE, s, hk, hd, hZxs⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxE, s, hk, hd, hZxs⟩))))
        · rcases hnonZn s hsZn with ⟨hk, hd⟩ | ⟨hk, hd⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, s, ho, hk, hd, hZxs⟩)))))
          · apply hR6
            obtain ⟨a, ha, hnp⟩ := hS.genNC x s ho hk hd
            rw [hZxs]; exact hsv a _ ha hnp
      · obtain ⟨s₁, s₂, hs⟩ := Multiset.card_eq_two.1 hc
        have h1 : s₁ ∈ Zn := by rw [hs]; simp
        have h2 : s₂ ∈ Zn := by rw [hs]; simp
        have hsum : F.deg s₁ + F.deg s₂ ≤ 14 := by
          have : F.divDeg Zn = F.deg s₁ + F.deg s₂ := by rw [hs]; simp [F2Model.divDeg]
          omega
        have k1 : F.kind s₁ = FKind.supersingular ∧ F.deg s₁ = 7 := by
          rcases hnonZn s₁ h1 with h | ⟨-, h⟩
          · exact h
          · have := hn7 s₂ h2; omega
        have k2 : F.kind s₂ = FKind.supersingular ∧ F.deg s₂ = 7 := by
          rcases hnonZn s₂ h2 with h | ⟨-, h⟩
          · exact h
          · have := hn7 s₁ h1; omega
        apply hR6
        rcases hdeg8 x hxk hx8 with ho | ho
        · -- exceptional `O₈ + 2SS₇`: `σ⁷ - 1` kills `x`
          obtain ⟨b, hb, hxb⟩ := ho
          obtain ⟨a, ha, hnp⟩ := hS.exc2ss s₁ s₂ k1.1 k1.2 k2.1 k2.2
          have hcop := coprime_of_diamondOrder (by decide : Nat.Prime 113) ha
          refine ⟨a, [(1, 7), (-1, 0)], 3, hcop, by decide, by simp, ?_⟩
          have hkill : H.alphaDiv a [(1, 7), (-1, 0)] 3 Zo = 0 := by
            apply alphaDiv_pow_fixed H a 3 7 Zo _ (hC.A_dia a hcop 3)
            intro y hy
            rw [hx, Multiset.mem_singleton] at hy
            rw [hy, hxb]
            exact hC.exc_fix a ha b hb
          rw [hsplit, alphaDiv_add, hkill, zero_add, hs]
          exact hnp
        · obtain ⟨a, ha, hnp⟩ := hS.gen2ss x s₁ s₂ ho k1.1 k1.2 k2.1 k2.2
          have : Z = {x, s₁, s₂} := by
            rw [hsplit, hx, hs, Multiset.singleton_add]; rfl
          rw [this]; exact hsv a _ ha hnp
    · -- `x` of degree `11, …, 15` plus one `SS₇`
      apply hR6
      have hcard : Multiset.card Zn ≤ 1 := by omega
      have hcpos := Multiset.card_pos.2 hZn0
      obtain ⟨s, hs⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card Zn = 1)
      have hsZn : s ∈ Zn := by rw [hs]; exact Multiset.mem_singleton_self s
      have hsd : F.deg s ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hsZn)
      have hks : F.kind s = FKind.supersingular ∧ F.deg s = 7 := by
        rcases hnonZn s hsZn with h | ⟨-, h⟩
        · exact h
        · omega
      obtain ⟨q, hq, hnp⟩ := hS.d2 x hxk hxc hx11 (by omega)
      refine ⟨2, [(1, 1), (-1, 0)], q, by decide, by decide, hq, ?_⟩
      rw [← HeckeF2.sieveDiv_eq_alphaDiv]
      have hkill : H.sieveDiv 2 q Zn = 0 :=
        sieveDiv_frob2 H q Zn (fun y hy => hC.frob2 y (by
          rw [hs, Multiset.mem_singleton] at hy; rw [hy]; exact Or.inl hks.1))
          (hC.A_dia 2 (by decide) q)
      rw [hsplit, sieveDiv_add, hkill, add_zero, hx]
      exact hnp
  · -- two ordinary points `x, y`, nothing else
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 (hcZo.trans h2')
    have hxZ : x ∈ Zo := by rw [hxy]; simp
    have hyZ : y ∈ Zo := by rw [hxy]; simp
    have hsumxy : F.divDeg Zo = F.deg x + F.deg y := by rw [hxy]; simp [F2Model.divDeg]
    have hx8 := hD8 _ (hC.complete_ord x (hcen x hxZ).1 (hle x (hZoZ x hxZ).1)).2
    have hy8 := hD8 _ (hC.complete_ord y (hcen y hyZ).1 (hle y (hZoZ y hyZ).1)).2
    have hZn0 : Zn = 0 := by
      by_contra hZn0
      obtain ⟨y0, hy0⟩ := Multiset.exists_mem_of_ne_zero hZn0
      have : F.deg y0 ≤ F.divDeg Zn := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy0)
      have := hn7 y0 hy0
      omega
    have hZxy : Z = {x, y} := by rw [hsplit, hZn0, add_zero, hxy]
    by_cases hb : InOrbit113 rep 2 x ∧ InOrbit113 rep 2 y
    · obtain ⟨⟨a, ha, hxa⟩, ⟨b, hb', hyb⟩⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨x, hxa ▸ hC.o8_orbit a ha, y, hyb ▸ hC.o8_orbit b hb', hZxy⟩))
    · apply hR6
      obtain ⟨a, ha, hnp⟩ := hS.pair x y (hcen x hxZ).1 (hcen x hxZ).2 (hcen y hyZ).1
        (hcen y hyZ).2 (by omega) hb
      rw [hZxy]; exact hsv a _ ha hnp

end Coverage

/-- **`hecke_sieve` at `113`** for the real model, from the sieve and the separate input
`NoGenericO8SS7` (O). -/
theorem hecke_sieve_113 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 113} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hC : Census113Link F H E rep) (hS : Records113 F H rep) (hO : NoGenericO8SS7 R rep)
    {d : ℕ} (hd : IsLocal d 113) (w : PointOfOrder d 113) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 113 ((toLocalModel X F R E).Z w) := by
  have hdd : d ∈ degs 113 := mem_degs hd
  rw [degs_113] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  subst hdd
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage113 hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) hdeg
  set M := toLocalModel X F R E with hM
  show R.Zsub w = 0 ∨ (22 = 22 ∧ M.IsSumOf (table5Types 113) (R.Zsub w)) ∨
    (22 = 22 ∧ (IsOne M.O8_113 (R.Zsub w) ∨ IsPair M.O8_113 M.O8_113 (R.Zsub w) ∨
      IsPair M.O8_113 (M.SS 113 7) (R.Zsub w) ∨ IsPair M.O8_113 (M.NC 113 14) (R.Zsub w)))
  rcases hcov with hsum | ⟨y, hyE, h1⟩ | ⟨y₁, hy₁, y₂, hy₂, h2⟩ | ⟨y, hyE, s, hk, hs, h2⟩ |
      ⟨y, hyE, n, hk, hn, h2⟩ | hgen | ⟨a, α, q, ha, hα, hq, hnp⟩
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro x hx
    have : x.val ∈ R.Zfull w := by
      rw [← R.Zsub_val]
      exact Multiset.mem_map_of_mem _ hx
    exact hsum x.val this
  · obtain ⟨x, hx, hZ⟩ := RedModel.Zsub_singleton (R := R) w h1
    exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨x, show x.val ∈ E.O8_113 by rw [hx]; exact hyE, hZ⟩⟩)
  · obtain ⟨x₁, x₂, hx₁, hx₂, hZ⟩ := RedModel.Zsub_pair (R := R) w h2
    exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨x₁, show x₁.val ∈ E.O8_113 by rw [hx₁]; exact hy₁,
      x₂, show x₂.val ∈ E.O8_113 by rw [hx₂]; exact hy₂, hZ⟩)⟩)
  · obtain ⟨x₁, x₂, hx₁, hx₂, hZ⟩ := RedModel.Zsub_pair (R := R) w h2
    refine Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨x₁, show x₁.val ∈ E.O8_113 by
      rw [hx₁]; exact hyE, x₂, ⟨?_, ?_⟩, hZ⟩))⟩)
    · show toKind (F.kind x₂.val) = Kind.supersingular
      rw [hx₂, hk]; rfl
    · show F.deg x₂.val = 7
      rw [hx₂, hs]
  · obtain ⟨x₁, x₂, hx₁, hx₂, hZ⟩ := RedModel.Zsub_pair (R := R) w h2
    refine Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨x₁, show x₁.val ∈ E.O8_113 by
      rw [hx₁]; exact hyE, x₂, ⟨?_, ?_⟩, hZ⟩))⟩)
    · show toKind (F.kind x₂.val) = Kind.nonRationalCusp
      rw [hx₂, hk]; rfl
    · show F.deg x₂.val = 14
      rw [hx₂, hn]
  · exact absurd hgen (hO w)
  · obtain ⟨hqp, hq2, -, hq7⟩ := mem_357 hq
    exact absurd (hH.hecke_aug0 w a α q (by decide) (by decide) (by decide) (by decide) ha hα hqp
      hq2 (by omega)) hnp

end Paper57.Stage2.Sieve
