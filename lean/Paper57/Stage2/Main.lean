import Paper57.Stage2.Examples.All
import Paper57.Stage2.Examples.LowerFull
import Paper57.Stage2.Global.Large2
import Paper57.Stage2.Bound.CorBound
import Paper57.Stage2.Sieve.Inputs2
import Paper57.Stage2.Stab.Local3
import Paper57.Stage2.Hecke.Local4
import Paper57.Stage2.Rel.Local7

/-!
# Paper 57, Stage 2: Theorem 1.1 from the Stage 2 inputs

The results of Stage 2 are assembled here.

* **Positive direction (Section 3), track B:** `Examples.lower_unconditional` proves
  `claimed d ⊆ S d` for `9 ≤ d ≤ 22` with no hypotheses (the 62 examples of Table 1, 14 explicit
  examples replacing the uses of `lem:RR`, and 21 explicit examples in degrees `≤ 9` replacing the
  cited classifications, all kernel-checked; base change by Stage 1's `basechange`). Stage 1's
  `LowerInputs` is therefore not an input of `Stage2.main`.
* **Section 4, tracks C and C2:** `Global.GlobalCore2` and `Bound.LargeInputs3`, with
  `GlobalCore2.toGlobalCore`, `LargeInputs3.toLargeInputs2` (`cor:bound` proved from
  `Bound.CorBoundInputs`: kernel-checked rank certificates of `lem:intersection` and enumeration of
  the `2`-admissible primes, with `prop:dyadic`, `lem:intersection` and Hasse/Waterhouse as inputs)
  and `LargeInputs2.toLargeInputs` proving Stage 1's `GlobalCore` and `LargeInputs` from them;
  Stage 1's `prop_large` and `global` are then applied unchanged.
* **Sections 5 and 6, tracks A, A2, A3, A4 and A5:** `Rel.LocalInputs7`, in which the reduction `Z` of a
  witness is *defined* from the trace divisor and the specialisation of closed points, the Hecke
  sieve is derived at all 160 pairs of Table 4 from `lem:hecke`, the census and indexed
  non-principality records (track A), `lem:stabgen`, `lem:stab` are proved and give most of the
  Section 6 exclusions (track A2), and `lem:hecke` itself is proved from `lem:torsion` b), c),
  `lem:finite` and the reduction of divisor classes (track A3), and the formal-immersion cases of
  `prop:cusps`, `prop:37` and `prop:43` are derived from `lem:fi` b) and indexed formal-immersion
  records (track A4), and `prop:53`, the relative case of `prop:cusps` at (22, 61) and the last step
  of `prop:nonordinary` are derived from `lem:relD`, relative records, Mazur and `lem:Y73`,
  `lem:Y89`, and the nonic case of `prop:37` from [MSD] and the fibres of X₁(37) → X₀(37) over
  its rational points (track A5); `LocalInputs7.toLocalInputs4`, `LocalInputs4.toLocalInputs3`,
  `LocalInputs3.toLocalInputs2` and `LocalInputs2.toLocalInputs` give Stage 1's `LocalInputs`,
  and Stage 1's `local_exclusion` is applied unchanged.

The definitions of `S` and `claimed` are those of `Paper57/Defs.lean` (frozen in Stage 1).
-/

namespace Paper57.Stage2

open Paper57

/-- The inputs of Stage 2: Section 4 (`GlobalCore2`, `LargeInputs3`) and Sections 5–6
(`LocalInputs7`). Section 3 needs no input. -/
structure Inputs : Type 1 where
  /-- Section 4 apart from Proposition 4.11 (track C) -/
  core : Global.GlobalCore2
  /-- the remaining inputs of Proposition 4.11 (tracks C and C2) -/
  large : Bound.LargeInputs3 core
  /-- Sections 5 and 6 (tracks A, A2, A3, A4, A5) -/
  loc : Rel.LocalInputs7

/-- Stage 1's `GlobalInputs` (Section 4 with Proposition 4.11 proved by `prop_large`). -/
noncomputable def Inputs.global (I : Inputs) : GlobalInputs :=
  I.large.toLargeInputs2.toLargeInputs.toGlobalInputs

/-- For comparison with Stage 1: the Stage 1 `Inputs` obtained from the Stage 2 inputs and a
Stage 1 `LowerInputs`. `Stage2.main` does not use it (Section 3 is proved outright). -/
noncomputable def Inputs.toStage1 (I : Inputs) (L : LowerInputs) : Paper57.Inputs :=
  ⟨L, I.core.toGlobalCore, I.large.toLargeInputs2.toLargeInputs, I.loc.toLocalInputs4.toLocalInputs3.toLocalInputs2.toLocalInputs⟩

/-- The positive direction of Theorem 1.1, with no hypotheses. -/
theorem claimed_subset_S {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : claimed d ⊆ S d :=
  Examples.lower_unconditional h9 h22

/-- Theorem 1.1, membership form, from the Stage 2 inputs. -/
theorem mem_S_iff (I : Inputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ S d ↔ p ∈ claimed d := by
  constructor
  · intro hp
    rcases Paper57.global I.global h9 h22 hp with h | h
    · exact h
    · exact absurd hp (Sieve.local_exclusion2 I.loc.toLocalInputs4.toLocalInputs3.toLocalInputs2 h)
  · intro hp
    exact claimed_subset_S h9 h22 hp

/-- For `9 ≤ d ≤ 22`, `S(d)` is the set listed in Theorem 1.1. -/
theorem S_eq_claimed (I : Inputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : S d = claimed d :=
  Set.ext (mem_S_iff I h9 h22)

/-- Theorem 1.1 (`thm:main`), as printed, from the Stage 2 inputs. -/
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

/-- Consistency with Stage 1: `Stage2.mem_S_iff` agrees with Stage 1's `mem_S_iff` applied to
`Inputs.toStage1` (both are proofs of the same proposition; this records that the Stage 1
theorem is reachable from the Stage 2 inputs). -/
theorem mem_S_iff_stage1 (I : Inputs) (L : LowerInputs) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22)
    (p : ℕ) : p ∈ S d ↔ p ∈ claimed d :=
  Paper57.mem_S_iff (I.toStage1 L) h9 h22 p

end Paper57.Stage2
