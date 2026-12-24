import Paper57.Stage2.Examples.LowerRR
import Paper57.Stage2.Examples.Ex.D1P2
import Paper57.Stage2.Examples.Ex.D1P3
import Paper57.Stage2.Examples.Ex.D1P5
import Paper57.Stage2.Examples.Ex.D1P7
import Paper57.Stage2.Examples.Ex.D2P11
import Paper57.Stage2.Examples.Ex.D2P13
import Paper57.Stage2.Examples.Ex.D3P11
import Paper57.Stage2.Examples.Ex.D3P13
import Paper57.Stage2.Examples.Ex.D4P17
import Paper57.Stage2.Examples.Ex.D5P17
import Paper57.Stage2.Examples.Ex.D5P19
import Paper57.Stage2.Examples.Ex.D6P19
import Paper57.Stage2.Examples.Ex.D6P37
import Paper57.Stage2.Examples.Ex.D7P17
import Paper57.Stage2.Examples.Ex.D7P19
import Paper57.Stage2.Examples.Ex.D7P23
import Paper57.Stage2.Examples.Ex.D8P19
import Paper57.Stage2.Examples.Ex.D8P23
import Paper57.Stage2.Examples.Ex.D9P17
import Paper57.Stage2.Examples.Ex.D9P19
import Paper57.Stage2.Examples.Ex.D9P23

/-!
# Paper 57, Stage 2 (track B): `prop:lower` with no inputs

`Paper57.lower` uses, besides Table 1 and `lem:RR`, the external results (E) of `LowerInputs`
(Mazur, Parent, [DKSS], Khawaja, [NV]), always through `lem:basechange` from an explicit
existence statement `p ∈ S d'` with `d' ≤ 9`. Here these are replaced by 21 explicit examples
(`smallTable`, kernel-checked like the examples of Table 1):

* `(1, p)`, `p = 2, 3, 5, 7`: classical rational examples (`y² = x³ - x`, `y² + y = x³`, and the
  Tate normal forms `b = c = 1`, `b = 4, c = 2`);
* `(6, 37)`, `(9, 17)`: van Hoeij's low-degree places (`LowDegreePlaces`, the `(9, 17)` point is
  `2·P` for a point `P` of order `34`); `(7, 23)`: the archive (`degree21/verify_occurrences.m`);
* the others: new computations, fibres of a function of degree `d` on Sutherland's models of
  `X₁(p)` (`scripts/stage2/examples/extract_small.py`).

Result: `lower_unconditional : 9 ≤ d → d ≤ 22 → claimed d ⊆ S d`, with no hypotheses: the
inclusion `claimed d ⊆ S d` of Theorem 1.1 is proved outright.
-/

namespace Paper57.Stage2.Examples

open Paper57

/-- Explicit examples in degrees `d ≤ 9`. -/
def smallTable : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (1, 5), (1, 7), (2, 11), (2, 13), (3, 11), (3, 13), (4, 17), (5, 17), (5, 19), (6, 19), (6, 37), (7, 17), (7, 19), (7, 23), (8, 19), (8, 23), (9, 17), (9, 19), (9, 23)]

theorem smallTable_mem : ∀ x ∈ smallTable, x.2 ∈ S x.1 := by
  simp only [smallTable, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨D1P2.mem_S,
    D1P3.mem_S,
    D1P5.mem_S,
    D1P7.mem_S,
    D2P11.mem_S,
    D2P13.mem_S,
    D3P11.mem_S,
    D3P13.mem_S,
    D4P17.mem_S,
    D5P17.mem_S,
    D5P19.mem_S,
    D6P19.mem_S,
    D6P37.mem_S,
    D7P17.mem_S,
    D7P19.mem_S,
    D7P23.mem_S,
    D8P19.mem_S,
    D8P23.mem_S,
    D9P17.mem_S,
    D9P19.mem_S,
    D9P23.mem_S⟩

/-- All explicit examples: Table 1, the `lem:RR` replacements and the small degrees. -/
def allTable : List (ℕ × ℕ) := examplesTable ++ rrTable ++ smallTable

theorem all_mem : ∀ d p : ℕ, (d, p) ∈ allTable → p ∈ S d := by
  intro d p h
  simp only [allTable, List.mem_append] at h
  rcases h with (h | h) | h
  · exact examples_proved d p h
  · exact rr_examples d p h
  · exact smallTable_mem (d, p) h

/-- One prime of the case split: an explicit example, or `lem:basechange` from one. -/
syntax "lower_step4" : tactic
macro_rules
  | `(tactic| lower_step4) => `(tactic| first
      | (refine all_mem _ _ ?_ <;> decide)
      | (refine basechange (d' := 1) ?_ ?_ (all_mem 1 _ ?_) <;> decide)
      | (refine basechange (d' := 2) ?_ ?_ (all_mem 2 _ ?_) <;> decide)
      | (refine basechange (d' := 3) ?_ ?_ (all_mem 3 _ ?_) <;> decide)
      | (refine basechange (d' := 4) ?_ ?_ (all_mem 4 _ ?_) <;> decide)
      | (refine basechange (d' := 5) ?_ ?_ (all_mem 5 _ ?_) <;> decide)
      | (refine basechange (d' := 6) ?_ ?_ (all_mem 6 _ ?_) <;> decide)
      | (refine basechange (d' := 7) ?_ ?_ (all_mem 7 _ ?_) <;> decide)
      | (refine basechange (d' := 8) ?_ ?_ (all_mem 8 _ ?_) <;> decide)
      | (refine basechange (d' := 9) ?_ ?_ (all_mem 9 _ ?_) <;> decide)
      | (refine basechange (d' := 10) ?_ ?_ (all_mem 10 _ ?_) <;> decide)
      | (refine basechange (d' := 11) ?_ ?_ (all_mem 11 _ ?_) <;> decide))

/-- **`prop:lower` with no inputs**: for `9 ≤ d ≤ 22`, every prime of the right-hand side of
Theorem 1.1 lies in `S d`. -/
theorem lower_unconditional {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : claimed d ⊆ S d := by
  apply subset_of_list h9 h22
  interval_cases d
  all_goals
    intro p hp
    simp only [lowerList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals lower_step4

end Paper57.Stage2.Examples
