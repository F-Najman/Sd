import Paper57.Defs
import Mathlib.Tactic

/-!
# Paper 57, Stage 1: checks of the frozen tables (coordinator)

* `claimedList d`: the right-hand side of Theorem 1.1 as an explicit list, and `mem_claimed_iff`:
  for `9 ≤ d ≤ 22`, `p ∈ claimed d ↔ p ∈ claimedList d`.
* The counts used to compare with the manuscript: 188 positive pairs, 160 pairs in Table 4 at 19
  distinct primes, and the endpoints and isolated extras of every row.

The lists printed by `#eval` at the end are compared with the TeX source by
`scripts/compare_tables.py` (an independent parser of `sections/01_intro.tex` and
`sections/04_global.tex`).
-/

namespace Paper57

/-- The bound `b` and the extra primes of the row of Theorem 1.1 for `d`. -/
def claimedRow : ℕ → ℕ × List ℕ
  | 9 => (31, [])
  | 11 => (31, [])
  | 10 => (37, [])
  | 13 => (37, [])
  | 16 => (37, [])
  | 12 => (37, [43])
  | 15 => (37, [43])
  | 14 => (43, [])
  | 17 => (43, [])
  | 18 => (43, [])
  | 19 => (43, [])
  | 20 => (47, [61])
  | 21 => (47, [])
  | 22 => (53, [67])
  | _ => (0, [])

/-- The right-hand side of Theorem 1.1 as an explicit list. -/
def claimedList (d : ℕ) : List ℕ := primesFromTo 2 (claimedRow d).1 ++ (claimedRow d).2

lemma mem_primesFromTo {a b p : ℕ} : p ∈ primesFromTo a b ↔ a ≤ p ∧ p ≤ b ∧ p.Prime := by
  unfold primesFromTo
  simp only [List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨by omega, by omega, by simpa using hp⟩
  · rintro ⟨h1, h2, hp⟩
    exact ⟨⟨p - a, by omega, by simp; omega⟩, by simpa using hp⟩

lemma mem_P_iff_mem_primesFromTo {b p : ℕ} : p ∈ P b ↔ p ∈ primesFromTo 2 b := by
  rw [mem_primesFromTo]
  simp only [P, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hb⟩; exact ⟨hp.two_le, hb, hp⟩
  · rintro ⟨-, hb, hp⟩; exact ⟨hp, hb⟩

/-- For `9 ≤ d ≤ 22`, membership in the right-hand side of Theorem 1.1 is membership in
`claimedList d`. -/
theorem mem_claimed_iff {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ claimed d ↔ p ∈ claimedList d := by
  interval_cases d <;>
    simp only [claimed, claimedList, claimedRow, List.mem_append, List.mem_cons,
      or_false, Set.mem_union, Set.mem_singleton_iff, mem_P_iff_mem_primesFromTo, List.not_mem_nil]

instance (d p : ℕ) : Decidable (p ∈ claimedList d) := inferInstance

/-- The printed rows: `(d, list of primes in S(d))`. -/
def claimedTable : List (ℕ × List ℕ) := (List.range' 9 14).map fun d => (d, claimedList d)

/-- 188 positive degree–prime pairs. -/
theorem card_claimed : ((List.range' 9 14).map fun d => (claimedList d).length).sum = 188 := by
  decide

set_option maxRecDepth 20000 in
/-- Every listed element is prime and the lists have no repetitions. -/
theorem claimedList_prime_nodup :
    ∀ d ∈ List.range' 9 14, (claimedList d).Nodup ∧ ∀ p ∈ claimedList d, p.Prime := by
  decide

/-- 160 pairs in Table 4. -/
theorem card_local : ((List.range' 9 14).map fun d => (localPrimes d).length).sum = 160 := by
  decide

set_option maxRecDepth 20000 in
/-- Table 4 involves 19 distinct primes. -/
theorem card_local_primes :
    (((List.range' 9 14).flatMap localPrimes).dedup).length = 19 := by
  decide

set_option maxRecDepth 20000 in
/-- The rows of Table 4 consist of primes without repetitions, and are disjoint from the rows of
Theorem 1.1. -/
theorem localPrimes_prime_nodup_disjoint :
    ∀ d ∈ List.range' 9 14, (localPrimes d).Nodup ∧ (∀ p ∈ localPrimes d, p.Prime) ∧
      ∀ p ∈ localPrimes d, p ∉ claimedList d := by
  decide

end Paper57

/-! Cross-check output (not part of any proof). -/
#eval Paper57.claimedTable
#eval (List.range' 9 14).map fun d => (d, Paper57.localPrimes d)
