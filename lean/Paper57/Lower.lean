import Paper57.Defs
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Paper 57, Stage 1: the positive direction (Section 3, `prop:lower`)

Derickx, Najman and Stoll, *Points of prime order on elliptic curves over number fields of degree 9
to 22*; manuscript `Overleaf manuscript` at commit `c179ab2`, `sections/03_lower.tex`.

Main result: `Paper57.lower : LowerInputs → 9 ≤ d → d ≤ 22 → claimed d ⊆ S d`.

* `lem:basechange` is proved in full (`Paper57.basechange`), both the point part (the image of a
  point under base change has the same order, `pointOfOrder_of_ext`) and the field part (every
  number field has an extension of every degree `n ≥ 1`, via an Eisenstein polynomial `X ^ n - π`
  over `𝓞 K`, `exists_ext_finrank`).
* The external results (the lower inclusions for `d ≤ 8`, [NV, Theorem 1.1]), `lem:RR` and the
  explicit examples of Table 1 (`table:examples`) are the fields of `LowerInputs`.
* The case split of the proof of `prop:lower` is done by finite reasoning: `claimed d` is replaced
  by an explicit list (`mem_claimed_iff_lowerList`, checked by `decide`), and every prime of every list is
  matched to one of the inputs or to `basechange`.
-/

open Polynomial

namespace Paper57

/-! ## `lem:basechange` -/

/-- Field part of `lem:basechange`: a number field `K` has, for every `n ≥ 1`, an extension field
`L` (in `Type`) with `[L : K] = n`. We take `L = K[X]/(X ^ n - π)` with `π ∈ 𝔭 \ 𝔭²` for a nonzero
prime `𝔭` of `𝓞 K`; the polynomial is Eisenstein at `𝔭`, hence irreducible over `𝓞 K`, hence over
`K` by Gauss's lemma. (The paper uses `X ^ n - ℓ` for a rational prime `ℓ` unramified in `K`.) -/
theorem exists_ext_finrank (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), Module.finrank K L = n := by
  obtain ⟨𝔭, hne, hprime⟩ :=
    Ring.not_isField_iff_exists_prime.mp (NumberField.RingOfIntegers.not_isField K)
  obtain ⟨π, hπ, hπ2⟩ := 𝔭.exists_mem_pow_notMem_pow_succ hne hprime.ne_top 1
  rw [pow_one] at hπ
  have hn0 : n ≠ 0 := hn.ne'
  set f : (NumberField.RingOfIntegers K)[X] := X ^ n - C π with hf
  have hmon : f.Monic := monic_X_pow_sub_C π hn0
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C π
  have heis : f.IsEisensteinAt 𝔭 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff]; exact fun h => hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro m hm
      rw [hdeg] at hm
      simp only [hf, coeff_sub, coeff_X_pow, coeff_C]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hm.ne)]
      split_ifs <;> simp [hπ]
    · simp only [hf, coeff_sub, coeff_X_pow, coeff_C, (Ne.symm hn0), ite_false, ite_true, zero_sub,
        Ideal.neg_mem_iff]
      exact hπ2
  have hirr : Irreducible f := heis.irreducible hprime hmon.isPrimitive (by rw [hdeg]; exact hn)
  have hirrK : Irreducible (X ^ n - C (algebraMap _ K π)) := by
    have := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
    simpa [hf] using this
  have := Fact.mk hirrK
  refine ⟨AdjoinRoot (X ^ n - C (algebraMap _ K π)), inferInstance, inferInstance, ?_⟩
  exact (finrank_quotient_span_eq_natDegree (K := K)).trans (natDegree_X_pow_sub_C _)


/-- Part (i) of `lem:basechange`: a point of order `p` over `K` stays a point of order `p` over any
extension field `L` of `K`. -/
theorem pointOfOrder_of_ext {d p : ℕ} (W : PointOfOrder d p) (L : Type) [Field L] [NumberField L]
    [Algebra W.K L] (m : ℕ) (hL : Module.finrank W.K L = m) : Nonempty (PointOfOrder (d * m) p) := by
  classical
  have : IsScalarTower ℚ W.K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hfin : Module.finrank ℚ L = d * m := by
    rw [← Module.finrank_mul_finrank ℚ W.K L, W.finrank_eq, hL]
  have : (W.E.baseChange L).IsElliptic := inferInstanceAs (W.E.map (algebraMap W.K L)).IsElliptic
  let Q : (W.E.baseChange L).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.E.toAffine) (Algebra.ofId W.K L) W.P
  refine ⟨{ K := L, finrank_eq := hfin, E := W.E.baseChange L, P := Q, addOrderOf_eq := ?_ }⟩
  exact (addOrderOf_injective _ (WeierstrassCurve.Affine.Point.map_injective _) W.P).trans
    W.addOrderOf_eq

/-- `lem:basechange`: if `d' ∣ d` and `d > 0`, then `S d' ⊆ S d`. -/
theorem basechange {d' d : ℕ} (h : d' ∣ d) (hd : 0 < d) : S d' ⊆ S d := by
  rintro p ⟨hp, ⟨W⟩⟩
  obtain ⟨m, rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_mul_pos_left hd
  obtain ⟨L, _, _, hL⟩ := exists_ext_finrank W.K m hm
  have : Module.Finite W.K L := Module.finite_of_finrank_pos (hL ▸ hm)
  have : NumberField L := NumberField.of_module_finite W.K L
  exact ⟨hp, pointOfOrder_of_ext W L m hL⟩


/-! ## The examples of Table 1 (`table:examples`) -/

/-- The 62 pairs `(d, p)` of Table 1 (`\label{table:examples}`, `sections/03_lower.tex`), for which
the paper gives an explicit point of order `p` over a number field of degree `d`. -/
def examplesTable : List (ℕ × ℕ) :=
  [(9, 29), (9, 31),
   (10, 23), (10, 29), (10, 31), (10, 37),
   (11, 19), (11, 23), (11, 29), (11, 31),
   (12, 23), (12, 29), (12, 31), (12, 43),
   (13, 19), (13, 23), (13, 29), (13, 31), (13, 37),
   (14, 29), (14, 31), (14, 37), (14, 41), (14, 43),
   (15, 23), (15, 29), (15, 31), (15, 37), (15, 43),
   (16, 29), (16, 31), (16, 37),
   (17, 23), (17, 29), (17, 31), (17, 37), (17, 41), (17, 43),
   (18, 41), (18, 43),
   (19, 23), (19, 29), (19, 31), (19, 37), (19, 41), (19, 43),
   (20, 41), (20, 43), (20, 47), (20, 61),
   (21, 29), (21, 31), (21, 37), (21, 41), (21, 43), (21, 47),
   (22, 37), (22, 41), (22, 43), (22, 47), (22, 53), (22, 67)]

/-! ## The inputs -/

/-- The unproved mathematics used by the positive direction (Section 3). Categories:
(E) external theorem, (O) outstanding original theory of this paper, (M) arithmetic/model
comparison, (F) finite computational evidence. -/
structure LowerInputs : Prop where
  /-- Mazur 1977 (`\cite{mazur}`, introduction): `S(1) = Primes(7)`. Only the inclusion
  `Primes(7) ⊆ S(1)` is used (in `lower`, for `d = 11, 13, 17, 19, 22`). (E) -/
  mazur : P 7 ⊆ S 1
  /-- Parent (`\cite{parent,parent2003}`, introduction): `S(3) = Primes(13)`. Only the inclusion
  `Primes(13) ⊆ S(3)` is used (in `lower`, for `d = 9`). (E) -/
  parent : P 13 ⊆ S 3
  /-- [DKSS, Theorem 1.2] (introduction): `S(5) = Primes(19)`. Only `Primes(19) ⊆ S(5)` is used
  (in `lower`, for `d = 10, 15, 20`). (E) -/
  dkss5 : P 19 ⊆ S 5
  /-- [DKSS, Theorem 1.2] (introduction): `S(6) = Primes(19) ∪ {37}`. The inclusion
  `Primes(19) ⊆ S(6)` is used (in `lower`, for `d = 12, 18`). (E) -/
  dkss6 : P 19 ⊆ S 6
  /-- [DKSS, Theorem 1.2] (introduction): `S(6) = Primes(19) ∪ {37}`. The membership
  `37 ∈ S(6)` is used (in `lower`, for `d = 12, 18`). (E) -/
  dkss6_37 : 37 ∈ S 6
  /-- [DKSS, Theorem 1.2] (introduction): `S(7) = Primes(23)`. Only `Primes(23) ⊆ S(7)` is used
  (in `lower`, for `d = 14, 21`). (E) -/
  dkss7 : P 23 ⊆ S 7
  /-- Khawaja (`\cite{khawaja}`, introduction): `S(8) = Primes(23)`. Only `Primes(23) ⊆ S(8)` is
  used (in `lower`, for `d = 16`). (E) -/
  khawaja : P 23 ⊆ S 8
  /-- [NV, Theorem 1.1] (cited in the proof of `prop:lower`): there are elliptic curves over
  number fields of degree `9` with points of order `17`, `19` and `23`. (E) -/
  nv : 17 ∈ S 9 ∧ 19 ∈ S 9 ∧ 23 ∈ S 9
  /-- `lem:RR`: if `d ≥ 2 g(X_1(p))`, then `p ∈ S(d)`; here stated for primes `p ≥ 5`, with the
  genus formula `g(X_1(p)) = (p - 5)(p - 7)/24` for primes `p ≥ 5` built in, and for `d ≥ 1`.
  The paper's proof uses the Riemann–Roch theorem on `X_1(p)` (a function whose only pole is a
  pole of order `d` at a rational cusp), Hilbert's irreducibility theorem, and that `X_1(p)` is a
  fine moduli space. In `lower` it is used only for `p ∈ {11, 13, 17}` (genus `1, 2, 5`) with
  `d ∈ {11, 13, 17, 19, 22}` and `p = 19` (genus `7`) with `d ∈ {17, 19, 22}`. (O)+(E) -/
  rr : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ d : ℕ, 0 < d → 2 * ((p - 5) * (p - 7) / 24) ≤ d → p ∈ S d
  /-- `table:examples` (proof of `prop:lower`): for each of the 62 pairs `(d, p)` of Table 1 there
  is an explicit elliptic curve over a number field of degree `d` with a point of order `p`
  (verified by Magma scripts; see `occurrences/README.md`). (F) -/
  examples : ∀ d p : ℕ, (d, p) ∈ examplesTable → p ∈ S d

/-! ## Explicit form of `claimed d` -/

instance (b p : ℕ) : Decidable (p ∈ P b) := decidable_of_iff (p.Prime ∧ p ≤ b) Iff.rfl

/-- The right-hand side of Theorem 1.1, as explicit lists (`mem_claimed_iff_lowerList`). -/
def lowerList : ℕ → List ℕ
  | 9 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  | 11 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  | 10 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  | 13 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  | 16 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  | 12 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43]
  | 15 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43]
  | 14 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  | 17 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  | 18 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  | 19 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  | 20 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61]
  | 21 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
  | 22 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 67]
  | _ => []

theorem claimed_le {d p : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (hp : p ∈ claimed d) : p ≤ 67 := by
  interval_cases d <;>
    simp only [claimed, P, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp <;> omega

theorem lowerList_le {d p : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (hp : p ∈ lowerList d) :
    p ≤ 67 := by
  revert p
  interval_cases d <;> decide

/-- For `9 ≤ d ≤ 22`, `claimed d` is the set of elements of the explicit list `lowerList d`. -/
theorem mem_claimed_iff_lowerList {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ claimed d ↔ p ∈ lowerList d := by
  by_cases hp : p < 68
  · revert p
    interval_cases d <;> (simp only [claimed]; decide)
  · exact ⟨fun h => absurd (claimed_le h9 h22 h) (by omega),
      fun h => absurd (lowerList_le h9 h22 h) (by omega)⟩

/-! ## Separate checks -/

/-- Table 1 has 62 entries. -/
theorem examplesTable_length : examplesTable.length = 62 := by decide

/-- Every pair `(d, p)` of Table 1 has `9 ≤ d ≤ 22` and `p ∈ claimed d`. -/
theorem examplesTable_claimed : ∀ x ∈ examplesTable, 9 ≤ x.1 ∧ x.1 ≤ 22 ∧ x.2 ∈ claimed x.1 := by
  have h : ∀ x ∈ examplesTable, 9 ≤ x.1 ∧ x.1 ≤ 22 ∧ x.2 ∈ lowerList x.1 := by decide
  intro x hx
  obtain ⟨h9, h22, hm⟩ := h x hx
  exact ⟨h9, h22, (mem_claimed_iff_lowerList h9 h22 _).mpr hm⟩

/-- The right-hand sides of Theorem 1.1 contain `188` primes in total (counted with the degree). -/
theorem claimed_total : ∑ d ∈ Finset.Icc 9 22, (claimed d).ncard = 188 := by
  have h : ∀ d ∈ Finset.Icc 9 22, (claimed d).ncard = (lowerList d).toFinset.card := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have : claimed d = ((lowerList d).toFinset : Set ℕ) := by
      ext p; simp [mem_claimed_iff_lowerList hd.1 hd.2]
    rw [this, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl h]
  decide

/-! ## `prop:lower` -/

/-- One prime of the case split of `prop:lower`: an explicit example of Table 1, base change
(`basechange`) from one of the inputs for `d' ≤ 8` (largest `d'` first), [NV], or `lem:RR`. Every
alternative checks its side conditions by `decide` at the tactic level, so it fails (and the next
one is tried) unless it closes the goal. -/
syntax "lower_step" term : tactic
macro_rules
  | `(tactic| lower_step $I) => `(tactic| first
      | (refine LowerInputs.examples $I _ _ ?_ <;> decide)
      | (refine basechange (d' := 8) ?_ ?_ (LowerInputs.khawaja $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 7) ?_ ?_ (LowerInputs.dkss7 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 6) ?_ ?_ (LowerInputs.dkss6 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 6) ?_ ?_ (LowerInputs.dkss6_37 $I) <;> decide)
      | (refine basechange (d' := 5) ?_ ?_ (LowerInputs.dkss5 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 3) ?_ ?_ (LowerInputs.parent $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 1) ?_ ?_ (LowerInputs.mazur $I ⟨?_, ?_⟩) <;> decide)
      | exact (LowerInputs.nv $I).1
      | exact (LowerInputs.nv $I).2.1
      | exact (LowerInputs.nv $I).2.2
      | (refine LowerInputs.rr $I _ ?_ ?_ _ ?_ ?_ <;> decide))

/-- Reduce `claimed d ⊆ S d` to the primes of the explicit list. -/
theorem subset_of_list {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (h : ∀ p ∈ lowerList d, p ∈ S d) :
    claimed d ⊆ S d :=
  fun p hp => h p ((mem_claimed_iff_lowerList h9 h22 p).mp hp)

/-- `prop:lower` for the degrees `d ∈ [9, 22]` other than `18, 20, 22`. -/
theorem lower_basic (I : LowerInputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (h18 : d ≠ 18)
    (h20 : d ≠ 20) (h22' : d ≠ 22) : claimed d ⊆ S d := by
  apply subset_of_list h9 h22
  interval_cases d <;> try omega
  all_goals
    intro p hp
    simp only [lowerList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals lower_step I

/-- `prop:lower` for `d ∈ {18, 20, 22}`, using `lem:basechange` from `d' = 9, 10, 11`. -/
theorem lower_ext (I : LowerInputs) {d : ℕ} (hd : d = 18 ∨ d = 20 ∨ d = 22) :
    claimed d ⊆ S d := by
  have h9 := lower_basic I (d := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h10 := lower_basic I (d := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h11 := lower_basic I (d := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rcases hd with rfl | rfl | rfl
  all_goals apply subset_of_list (by norm_num) (by norm_num)
  all_goals
    intro p hp
    simp only [lowerList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals first
    | lower_step I
    | (refine basechange (d' := 9) ?_ ?_ (h9 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)
    | (refine basechange (d' := 10) ?_ ?_ (h10 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)
    | (refine basechange (d' := 11) ?_ ?_ (h11 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)

/-- **`prop:lower`**: for `9 ≤ d ≤ 22`, every prime of the right-hand side of Theorem 1.1 lies in
`S d`. -/
theorem lower (I : LowerInputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : claimed d ⊆ S d := by
  by_cases h : d = 18 ∨ d = 20 ∨ d = 22
  · exact lower_ext I h
  · simp only [not_or] at h
    exact lower_basic I h9 h22 h.1 h.2.1 h.2.2

end Paper57
