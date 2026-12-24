import Paper57.Stage2.Sieve.Hecke
import Paper57.Stage2.Sieve.Records
import Paper57.Stage2.Sieve.Census53

/-!
# Paper 57, Stage 2, track A: the Hecke sieve at `p = 53` (`prop:sieve`, `9 ≤ d ≤ 21`)

Paper: `sections/05_local.tex` (`sec:census`, `lem:hecke`, Table `alpha`, `prop:sieve`, the row
`53 | 0, SS₁₃ | 9–21` of Table 7).

## Inputs

* `Census53 F rep` (M/F): the census of `X₁(53)_{𝔽₂}` in degree `≤ 21`, i.e. the identification
  `rep i` of the source `i` of the archive census (`Census53.blocks`, generated from
  `degree21/census_sources.log`) with a closed point of the real curve, with the census degree and
  kind, and *completeness*: every closed point of `X₁(53)_{𝔽₂}` of degree `≤ 21` which is not an
  `𝔽₂`-rational cusp is `⟨2⟩^k (rep i)` for a source `i` (`⟨2⟩` generates `Δ(53)`).
* `Records53 F H rep` (F): the non-principality records of the archive sieve: for every
  single-point record `r ∈ Census53.singles` and every ordinary source `i` in its range,
  `(⟨2⟩ - 1) A₃ (rep i)` is not principal; for every pair record `r ∈ Census53.pairs` and every
  pair task `(i, j, s)` of total degree `r.total`, `(⟨2⟩ - 1) A₃ (rep i + ⟨2⟩^s rep j)` is not
  principal.
* `HeckeEquiv F H 53 2 26` (M): `⟨2⟩` preserves kind and degree, has order dividing `26`,
  commutes with `A_q`, and preserves principality.
* `HeckeLemma R H` (O): `lem:hecke`.

## Proved here

* `coverage53`: every multiset `Z` of closed points of `X₁(53)_{𝔽₂}` off the `𝔽₂`-rational cusps
  with `deg Z ≤ 21` is `0`, or a single supersingular point of degree `13`, or has
  `(⟨2⟩ - 1) A₃ Z` not principal. The proof reduces `Z` to at most two points (all points have
  degree `≥ 9` by the census), translates by `Δ(53)` to a census source (or a pair task, choosing
  the smaller source index first and the shift in `[0, 13]` for a repeated source), and finds the
  record by the finite checks `blocks_ok`, `singles_ok`, `pairs_ok` (by `decide`).
* `coverage53_d`: the same for each `9 ≤ d ≤ 21` and `deg Z ≤ d`.
* `hecke_sieve_53`: Stage 1's `hecke_sieve` at `p = 53` for the real model `toLocalModel`.
-/

namespace Paper57.Stage2.Sieve

open Paper57 Paper57.Stage2.Sieve.Census53

namespace Census53

/-- The census blocks are consecutive from source `1` to source `8126`, with degrees in `[9, 21]`
and `orbits = last - first + 1` (finite check). -/
lemma blocks_ok : blocksChain 9 21 1 blocks nSources = true := by decide +kernel

/-- The supersingular source has degree `13`. -/
lemma ss_deg : srcDeg blocks ssIdx = 13 := by decide +kernel

/-- The single-point records cover the sources `1, …, 8126` (finite check). -/
lemma singles_ok : recChain 1 singles nSources = true := by decide +kernel

/-- There is a pair record of each total degree `18, …, 21` (finite check). -/
lemma pairs_ok : [18, 19, 20, 21].all (fun T => pairs.any (fun r => r.total == T)) = true := by
  decide +kernel

/-- The number of pair tasks of total degree `T` with both sources among `1, …, 26` (the sources of
degree `≤ 12`, which are the only ones that occur in a pair of total `≤ 21`). -/
def pairTaskCount (T : ℕ) : ℕ :=
  ((List.range 27).map fun i => ((List.range 27).map fun j =>
    if 1 ≤ i ∧ i ≤ j ∧ i ≠ ssIdx ∧ j ≠ ssIdx ∧ srcDeg blocks i + srcDeg blocks j = T then
      (if i = j then 14 else 26) else 0).sum).sum

/-- Consistency with the archive: the number of matrices of each pair record
(`degreeT/independent_rank_checks.json`) is the number of pair tasks of total `T`
(`120, 390, 720, 1664`). -/
lemma pairs_matrices : pairs.all (fun r => r.matrices == pairTaskCount r.total) = true := by
  decide +kernel

/-- Consistency with the archive: the number of matrices of each single-point record is the number
of ordinary sources of its range. -/
lemma singles_matrices : singles.all (fun r => r.matrices ==
    r.last + 1 - r.first - (if r.first ≤ ssIdx ∧ ssIdx ≤ r.last then 1 else 0)) = true := by
  decide +kernel

lemma srcDeg_bounds {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ nSources) :
    9 ≤ srcDeg blocks i ∧ srcDeg blocks i ≤ 21 :=
  blocksChain_deg _ _ _ _ _ blocks_ok i h1 h2

lemma singles_cover {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ nSources) :
    ∃ r ∈ singles, r.first ≤ i ∧ i ≤ r.last :=
  recChain_cover _ _ _ singles_ok i h1 h2

lemma pairs_cover {T : ℕ} (h1 : 18 ≤ T) (h2 : T ≤ 21) : ∃ r ∈ pairs, r.total = T := by
  have h := pairs_ok
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h T (by simp; omega)

end Census53

/-- A pair task of total degree `T` (the enumeration of `degreeT/pair_sieve.py`): sources
`i ≤ j`, both ordinary, with degrees adding up to `T`, and a relative position `s < 26` of the
second point (`s ≤ 13` when `i = j`, as `{x, ⟨2⟩^s x}` and `{x, ⟨2⟩^{26-s} x}` are translates). -/
def PairTask (T i j s : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ j ∧ j ≤ nSources ∧ i ≠ ssIdx ∧ j ≠ ssIdx ∧
    srcDeg blocks i + srcDeg blocks j = T ∧ s < 26 ∧ (i = j → s ≤ 13)

/-- (M/F) The census of `X₁(53)_{𝔽₂}` in degree `≤ 21` (`sec:census`, `degree21/census_sources.m`
and `.log`): `rep i` is the closed point `(E_i, ±P_i)` of the source `i`, of the census degree and
kind, and the census is complete: every closed point of degree `≤ 21` other than the `𝔽₂`-rational
cusps is a `Δ(53)`-translate `⟨2⟩^k (rep i)` of a source. -/
structure Census53Link (F : F2Model) (rep : ℕ → F.Pt 53) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ nSources → F.deg (rep i) = srcDeg blocks i
  /-- (M/F) source `ssIdx = 27` is supersingular, every other source is ordinary -/
  rep_kind : ∀ i, 1 ≤ i → i ≤ nSources →
    F.kind (rep i) = if i = ssIdx then FKind.supersingular else FKind.ordinary
  /-- (M/F) census completeness: every closed point of degree `≤ 21` which is not an `𝔽₂`-rational
  cusp is in the `Δ(53)`-orbit of a source -/
  complete : ∀ y : F.Pt 53, F.kind y ≠ FKind.ratCusp → F.deg y ≤ 21 →
    ∃ i, 1 ≤ i ∧ i ≤ nSources ∧ ∃ k, y = (F.dia 2)^[k] (rep i)

/-- (F) + (M) The non-principality records of the sieve at `53`
(`degree17..21/independent_rank_checks.json`;
see `Census53.singles` and `Census53.pairs` for the file and entry of each record, and
`singles_matrices`, `pairs_matrices` for the agreement of the numbers of matrices with the numbers
of sources and pair tasks). The fields state the divisor `(⟨2⟩ - 1) A₃` of the closed point, resp.
of the pair (`full_sieve.py`, `pair_sieve.py`: `alpha = {1: 1, 0: -1}`, `DiamondRoot := 2`).
Operator: the archive's `σ` (`DiamondMatrix`, `DiamondRoot := 2`) acts as `⟨2⟩⁻¹` on points, so it
computed `(⟨2⟩⁻¹ - 1) A₃ Z`; the fields state `(⟨2⟩ - 1) A₃ Z = -⟨2⟩((⟨2⟩⁻¹ - 1) A₃ Z)`, which uses that
principality is invariant under `⟨2⟩` (`HeckeEquiv.principal_dia`) and under negation (M, not a field
of `HeckeEquiv`). The relative positions `s` of the pair tasks are the archive's shifts up to
`s ↦ -s`; the set of tasks is the same. -/
structure Records53 (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 53) : Prop where
  /-- (F) single-point records -/
  single : ∀ r ∈ singles, ∀ i, r.first ≤ i → i ≤ r.last → i ≠ ssIdx →
    ¬ H.Principal (H.sieveDiv 2 3 {rep i})
  /-- (F) pair records (all relative positions) -/
  pair : ∀ r ∈ pairs, ∀ i j s, PairTask r.total i j s →
    ¬ H.Principal (H.sieveDiv 2 3 {rep i, (F.dia 2)^[s] (rep j)})

section Coverage

variable {F : F2Model} {H : HeckeF2 F} {rep : ℕ → F.Pt 53}
  (hE : HeckeEquiv F H 53 2 26) (hC : Census53Link F rep) (hS : Records53 F H rep)

include hE hC in
lemma deg_ge_nine (y : F.Pt 53) (hy : F.kind y ≠ FKind.ratCusp) (hd : F.deg y ≤ 21) :
    9 ≤ F.deg y := by
  obtain ⟨i, h1, h2, k, rfl⟩ := hC.complete y hy hd
  rw [hE.deg_iter, hC.rep_deg i h1 h2]
  exact (Census53.srcDeg_bounds h1 h2).1

include hE in
lemma iter_eq_of_mod {m n : ℕ} (z : F.Pt 53) (h : m % 26 = n % 26) :
    (F.dia 2)^[m] z = (F.dia 2)^[n] z := by
  rw [hE.iter_mod m, hE.iter_mod n, h]

include hE hS in
/-- The pair case: two ordinary sources `i ≤ j` with total degree in `[18, 21]`, translated by
`⟨2⟩^k` and `⟨2⟩^l`. -/
lemma pair_case (i j k l : ℕ) (hij : i ≤ j) (h1 : 1 ≤ i) (hj : j ≤ nSources) (hi' : i ≠ ssIdx)
    (hj' : j ≠ ssIdx) (hT1 : 18 ≤ srcDeg blocks i + srcDeg blocks j)
    (hT2 : srcDeg blocks i + srcDeg blocks j ≤ 21) :
    ¬ H.Principal (H.sieveDiv 2 3 {(F.dia 2)^[k] (rep i), (F.dia 2)^[l] (rep j)}) := by
  obtain ⟨r, hr, hrT⟩ := Census53.pairs_cover hT1 hT2
  set s := (l + 26 - k % 26) % 26 with hs
  have hs26 : s < 26 := Nat.mod_lt _ (by norm_num)
  by_cases hcase : i = j → s ≤ 13
  · -- base point `⟨2⟩^k (rep i)`, relative position `s`
    have hZ : ({(F.dia 2)^[k] (rep i), (F.dia 2)^[l] (rep j)} : Multiset (F.Pt 53)) =
        ({rep i, (F.dia 2)^[s] (rep j)} : Multiset (F.Pt 53)).map ((F.dia 2)^[k]) := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rw [← Function.iterate_add_apply,
        iter_eq_of_mod hE (rep j) (show (k + s) % 26 = l % 26 by omega)]
    rw [hZ, hE.not_principal_iter]
    exact hS.pair r hr i j s ⟨h1, hij, hj, hi', hj', hrT.symm, hs26, hcase⟩
  · -- `i = j` and `s > 13`: base point `⟨2⟩^(k+s) (rep i) = ⟨2⟩^l (rep i)`, position `26 - s`
    push Not at hcase
    obtain ⟨rfl, hs13⟩ := hcase
    have hZ : ({(F.dia 2)^[k] (rep i), (F.dia 2)^[l] (rep i)} : Multiset (F.Pt 53)) =
        ({rep i, (F.dia 2)^[26 - s] (rep i)} : Multiset (F.Pt 53)).map ((F.dia 2)^[k + s]) := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rw [← Function.iterate_add_apply,
        iter_eq_of_mod hE (rep i) (show (k + s) % 26 = l % 26 by omega),
        iter_eq_of_mod hE (rep i) (show (k + s + (26 - s)) % 26 = k % 26 by omega)]
      exact Multiset.cons_swap _ _ _
    rw [hZ, hE.not_principal_iter]
    exact hS.pair r hr i i (26 - s) ⟨h1, le_rfl, hj, hi', hi', hrT.symm, by omega,
      fun _ => by omega⟩

include hE hC hS in
/-- **Coverage at `53`.** Every multiset `Z` of closed points of `X₁(53)_{𝔽₂}` off the
`𝔽₂`-rational cusps with `deg Z ≤ 21` is `0`, a single supersingular point of degree `13`, or has
`(⟨2⟩ - 1) A₃ Z` not principal. -/
theorem coverage53 (Z : Multiset (F.Pt 53)) (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp)
    (hdeg : F.divDeg Z ≤ 21) :
    Z = 0 ∨ (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 13 ∧ Z = {y}) ∨
      ¬ H.Principal (H.sieveDiv 2 3 Z) := by
  -- every point has degree `≤ 21`, hence `≥ 9`
  have hle : ∀ y ∈ Z, F.deg y ≤ 21 := fun y hy =>
    le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F.deg hy)) hdeg
  have hge : ∀ y ∈ Z, 9 ≤ F.deg y := fun y hy => deg_ge_nine hE hC y (hZ y hy) (hle y hy)
  have hcard : Multiset.card Z * 9 ≤ 21 := by
    have h := Multiset.card_nsmul_le_sum (s := Z.map F.deg) (a := 9) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact hge y hy)
    rw [Multiset.card_map, smul_eq_mul] at h
    unfold F2Model.divDeg at hdeg
    omega
  have hc : Multiset.card Z = 0 ∨ Multiset.card Z = 1 ∨ Multiset.card Z = 2 := by omega
  rcases hc with hc | hc | hc
  · exact Or.inl (Multiset.card_eq_zero.1 hc)
  · obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 hc
    have hy := Multiset.mem_singleton_self y
    obtain ⟨i, h1, h2, k, rfl⟩ := hC.complete _ (hZ _ hy) (hle _ hy)
    by_cases hss : i = ssIdx
    · right; left
      refine ⟨_, ?_, ?_, rfl⟩
      · rw [hE.kind_iter, hC.rep_kind i h1 h2]; simp [hss]
      · rw [hE.deg_iter, hC.rep_deg i h1 h2, hss, Census53.ss_deg]
    · right; right
      obtain ⟨r, hr, hr1, hr2⟩ := Census53.singles_cover h1 h2
      have := hS.single r hr i hr1 hr2 hss
      rw [← Multiset.map_singleton, hE.not_principal_iter]
      exact this
  · right; right
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
    have hx : x ∈ ({x, y} : Multiset (F.Pt 53)) := by simp
    have hy : y ∈ ({x, y} : Multiset (F.Pt 53)) := by simp
    have hsum : F.deg x + F.deg y ≤ 21 := by
      have := hdeg
      simp only [F2Model.divDeg, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at this
      exact this
    have hx9 := hge x hx
    have hy9 := hge y hy
    obtain ⟨i, hi1, hi2, k, rfl⟩ := hC.complete _ (hZ _ hx) (hle _ hx)
    obtain ⟨j, hj1, hj2, l, rfl⟩ := hC.complete _ (hZ _ hy) (hle _ hy)
    rw [hE.deg_iter, hC.rep_deg i hi1 hi2] at hsum hx9
    rw [hE.deg_iter, hC.rep_deg j hj1 hj2] at hsum hy9
    have hi' : i ≠ ssIdx := by
      rintro rfl; rw [Census53.ss_deg] at hsum; omega
    have hj' : j ≠ ssIdx := by
      rintro rfl; rw [Census53.ss_deg] at hsum; omega
    rcases le_total i j with hij | hji
    · exact pair_case hE hS i j k l hij hi1 hj2 hi' hj' (by omega) hsum
    · rw [Multiset.pair_comm]
      exact pair_case hE hS j i l k hji hj1 hi2 hj' hi' (by omega) (by omega)

include hE hC hS in
/-- Coverage at `53` for each `9 ≤ d ≤ 21`: every admissible `Z` of degree `≤ d` is `0`, `SS₁₃`,
or certified non-principal. -/
theorem coverage53_d (d : ℕ) (_hd9 : 9 ≤ d) (hd : d ≤ 21) (Z : Multiset (F.Pt 53))
    (hZ : ∀ y ∈ Z, F.kind y ≠ FKind.ratCusp) (hdeg : F.divDeg Z ≤ d) :
    Z = 0 ∨ (∃ y, F.kind y = FKind.supersingular ∧ F.deg y = 13 ∧ Z = {y}) ∨
      ¬ H.Principal (H.sieveDiv 2 3 Z) :=
  coverage53 hE hC hS Z hZ (le_trans hdeg hd)

end Coverage

/-- **`hecke_sieve` at `p = 53`** (`prop:sieve` at `53`), for the real model: the reduction `Z` of
the trace divisor of a point of order `53` over a number field of degree `d` (`9 ≤ d ≤ 21`) is `0`
or `SS₁₃`, i.e. Stage 1's `hecke_sieve` at `p = 53` for `toLocalModel X F R E`. Derived from
`lem:hecke` (`HeckeLemma`, with `α = ⟨2⟩ - 1`, `q = 3`) and the coverage. -/
theorem hecke_sieve_53 {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (E : ExcSets F) {rep : ℕ → F.Pt 53} (hX : X1Link X) (hR : RedLink R) (hH : HeckeLemma R H)
    (hE : HeckeEquiv F H 53 2 26) (hC : Census53Link F rep) (hS : Records53 F H rep)
    {d : ℕ} (hd : IsLocal d 53) (w : PointOfOrder d 53) :
    (toLocalModel X F R E).Z w = 0 ∨
      (toLocalModel X F R E).table7 d 53 ((toLocalModel X F R E).Z w) := by
  have hd' : 9 ≤ d ∧ d ≤ 21 := (range_53_0 d).1 ⟨hd, Nat.zero_le _⟩
  have hdeg := RedModel.Zfull_deg_le hX hR w
  have hcov := coverage53 hE hC hS (R.Zfull w) (RedModel.Zfull_not_ratCusp (R := R) w) (by omega)
  have hval := R.Zsub_val w
  rcases hcov with h0 | ⟨y, hk, hdy, h1⟩ | hnp
  · left
    show R.Zsub w = 0
    rw [h0] at hval
    exact Multiset.map_eq_zero.1 hval
  · right
    show (9 ≤ d ∧ d ≤ 21) ∧ (R.Zsub w = 0 ∨ IsOne ((toLocalModel X F R E).SS 53 13) (R.Zsub w))
    refine ⟨hd', Or.inr ?_⟩
    rw [h1] at hval
    obtain ⟨a, ha, hay⟩ := Multiset.map_eq_singleton.1 hval
    refine ⟨a, ⟨?_, ?_⟩, ha⟩
    · show toKind (F.kind a.val) = Kind.supersingular
      rw [hay, hk]; rfl
    · show F.deg a.val = 13
      rw [hay, hdy]
  · exact absurd (hH.hecke_dia w 2 3 (by decide) (by decide) (by decide) (by decide)
      (by norm_num) Nat.prime_three (by decide) (by decide)) hnp

end Paper57.Stage2.Sieve
