import Paper57.Defs
import Paper57.Checks
import Paper57.Lower
import Paper57.Global
import Paper57.Large
import Paper57.Local

/-!
# Paper 57, Stage 1: Theorem 1.1, conditional on explicit inputs

`Inputs` bundles the groups of hypotheses, one per part of the paper:

* `LowerInputs` (`Paper57/Lower.lean`): Section 3, the positive direction;
* `GlobalCore` (`Paper57/Global.lean`): Section 4 apart from Proposition 4.11, i.e. the inputs of
  Propositions 4.12 (proved there), 4.13 and 4.15;
* `LargeInputs` (`Paper57/Large.lean`): the inputs of Proposition 4.11 (`prop:large`, proved there
  from them, `Paper57.prop_large`);
* `LocalInputs` (`Paper57/Local.lean`): Sections 5 and 6, the exclusion of the pairs of Table 4.

`mem_S_iff_of` states the theorem with `GlobalInputs` (Section 4 with Proposition 4.11 as a single
field) in place of `GlobalCore` and `LargeInputs`, for use with another proof of Proposition 4.11.

Every field of these structures is documented with its paper label and its category (external
theorem, outstanding original theory, model comparison, finite computational evidence); see
`INVENTORY.md`. The theorems below are the paper's Theorem 1.1 (`thm:main`) in membership form and
as the printed equalities of sets, assembled as in the final proof of Section 6.
-/

namespace Paper57

/-- All the inputs of the conditional proof of Theorem 1.1. -/
structure Inputs : Type 1 where
  /-- Section 3 (positive direction) -/
  lower : LowerInputs
  /-- Section 4, apart from Proposition 4.11 -/
  core : GlobalCore
  /-- Proposition 4.11 (primes above `10^5`) -/
  large : LargeInputs core
  /-- Sections 5 and 6 (the pairs of Table 4) -/
  loc : LocalInputs

/-- The inputs of Section 4, with Proposition 4.11 proved from `LargeInputs`. -/
def Inputs.global (I : Inputs) : GlobalInputs := I.large.toGlobalInputs

/-- Theorem 1.1, membership form, from `GlobalInputs` (Proposition 4.11 as one field). -/
theorem mem_S_iff_of (L : LowerInputs) (G : GlobalInputs) (C : LocalInputs) {d : ℕ} (h9 : 9 ≤ d)
    (h22 : d ≤ 22) (p : ℕ) : p ∈ S d ↔ p ∈ claimed d := by
  constructor
  · intro hp
    rcases global G h9 h22 hp with h | h
    · exact h
    · exact absurd hp (local_exclusion C h)
  · intro hp
    exact lower L h9 h22 hp

/-- Theorem 1.1, membership form: for `9 ≤ d ≤ 22`, a prime `p` lies in `S(d)` if and only if it is
listed in Theorem 1.1. -/
theorem mem_S_iff (I : Inputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ S d ↔ p ∈ claimed d :=
  mem_S_iff_of I.lower I.global I.loc h9 h22 p

/-- Theorem 1.1, explicit membership form: for `9 ≤ d ≤ 22`, `p ∈ S(d)` if and only if `p` is a
prime at most the bound of the row of `d`, or one of the extra primes of that row. -/
theorem mem_S_iff_explicit (I : Inputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ S d ↔ (p.Prime ∧ p ≤ (claimedRow d).1) ∨ p ∈ (claimedRow d).2 := by
  rw [mem_S_iff I h9 h22, mem_claimed_iff h9 h22, claimedList, List.mem_append, mem_primesFromTo]
  constructor
  · rintro (⟨-, hb, hp⟩ | h)
    · exact Or.inl ⟨hp, hb⟩
    · exact Or.inr h
  · rintro (⟨hp, hb⟩ | h)
    · exact Or.inl ⟨hp.two_le, hb, hp⟩
    · exact Or.inr h

/-- For `9 ≤ d ≤ 22`, `S(d)` is the set listed in Theorem 1.1. -/
theorem S_eq_claimed (I : Inputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : S d = claimed d :=
  Set.ext (mem_S_iff I h9 h22)

/-- Theorem 1.1 (`thm:main`), as printed. -/
theorem main (I : Inputs) :
    S 9 = P 31 ∧ S 11 = P 31 ∧
    S 10 = P 37 ∧ S 13 = P 37 ∧ S 16 = P 37 ∧
    S 12 = P 37 ∪ {43} ∧ S 15 = P 37 ∪ {43} ∧
    S 14 = P 43 ∧ S 17 = P 43 ∧ S 18 = P 43 ∧ S 19 = P 43 ∧
    S 20 = P 47 ∪ {61} ∧
    S 21 = P 47 ∧
    S 22 = P 53 ∪ {67} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact S_eq_claimed I (by norm_num) (by norm_num)

end Paper57
