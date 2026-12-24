import Paper57.Stage2.Examples.All
import Paper57.Stage2.Examples.Ex.D11P11
import Paper57.Stage2.Examples.Ex.D11P13
import Paper57.Stage2.Examples.Ex.D11P17
import Paper57.Stage2.Examples.Ex.D13P11
import Paper57.Stage2.Examples.Ex.D13P13
import Paper57.Stage2.Examples.Ex.D13P17
import Paper57.Stage2.Examples.Ex.D17P11
import Paper57.Stage2.Examples.Ex.D17P13
import Paper57.Stage2.Examples.Ex.D17P17
import Paper57.Stage2.Examples.Ex.D17P19
import Paper57.Stage2.Examples.Ex.D19P11
import Paper57.Stage2.Examples.Ex.D19P13
import Paper57.Stage2.Examples.Ex.D19P17
import Paper57.Stage2.Examples.Ex.D19P19

/-!
# Paper 57, Stage 2 (track B): `prop:lower` without `lem:RR`

In `Paper57.lower`, `lem:RR` (the field `rr` of `LowerInputs`) is used only for the pairs
`(d, p)` with `d ∈ {11, 13, 17, 19, 22}`, `p ∈ {11, 13, 17}`, and `d ∈ {17, 19, 22}`, `p = 19`.
Here these uses are replaced by explicit examples (`rrTable`, kernel-checked like the examples of
Table 1), for `d ∈ {11, 13, 17, 19}`; `d = 22` follows from `d' = 11` by `lem:basechange`.
The examples for `d ∈ {11, 13}` are the archive's (`audit11/`, `degree13/`); those for
`d ∈ {17, 19}` are new computations by the archive's method (`audit11/verify_occurrence.m`): a
function of degree `d` on Sutherland's model of `X₁(p)`, a monomial `x^i y^j` (for `(19, 17)` the
modular unit `x^-4 (y-1)^-1`), specialised at `2`; `scripts/stage2/examples/extra_examples.m`,
Magma V2.30-1, log `logs/stage2/B/extra_examples.log`.

Result: `lower3 : LowerInputs3 → 9 ≤ d → d ≤ 22 → claimed d ⊆ S d`, where `LowerInputs3`
contains only the external results (E) of `LowerInputs` (no `rr`, no `examples`).
-/

namespace Paper57.Stage2.Examples

open Paper57

/-- The pairs for which `Paper57.lower` uses `lem:RR` (with `d ≠ 22`). -/
def rrTable : List (ℕ × ℕ) :=
  [(11, 11), (11, 13), (11, 17), (13, 11), (13, 13), (13, 17), (17, 11), (17, 13), (17, 17),
   (17, 19), (19, 11), (19, 13), (19, 17), (19, 19)]

theorem rrTable_mem : ∀ x ∈ rrTable, x.2 ∈ S x.1 := by
  simp only [rrTable, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨D11P11.mem_S, D11P13.mem_S, D11P17.mem_S, D13P11.mem_S, D13P13.mem_S, D13P17.mem_S,
    D17P11.mem_S, D17P13.mem_S, D17P17.mem_S, D17P19.mem_S, D19P11.mem_S, D19P13.mem_S,
    D19P17.mem_S, D19P19.mem_S⟩

theorem rr_examples : ∀ d p : ℕ, (d, p) ∈ rrTable → p ∈ S d :=
  fun d p h => rrTable_mem (d, p) h

/-- The external results (E) used by `prop:lower`: `Paper57.LowerInputs` without `rr` and
without `examples`. -/
structure LowerInputs3 : Prop where
  /-- Mazur: `Primes(7) ⊆ S(1)`. -/
  mazur : P 7 ⊆ S 1
  /-- Parent: `Primes(13) ⊆ S(3)`. -/
  parent : P 13 ⊆ S 3
  /-- [DKSS, Theorem 1.2]: `Primes(19) ⊆ S(5)`. -/
  dkss5 : P 19 ⊆ S 5
  /-- [DKSS, Theorem 1.2]: `Primes(19) ⊆ S(6)`. -/
  dkss6 : P 19 ⊆ S 6
  /-- [DKSS, Theorem 1.2]: `37 ∈ S(6)`. -/
  dkss6_37 : 37 ∈ S 6
  /-- [DKSS, Theorem 1.2]: `Primes(23) ⊆ S(7)`. -/
  dkss7 : P 23 ⊆ S 7
  /-- Khawaja: `Primes(23) ⊆ S(8)`. -/
  khawaja : P 23 ⊆ S 8
  /-- [NV, Theorem 1.1]: `17, 19, 23 ∈ S(9)`. -/
  nv : 17 ∈ S 9 ∧ 19 ∈ S 9 ∧ 23 ∈ S 9

/-- `LowerInputs3` together with the theorems `examples_proved` and `rr_examples` gives the old
inputs, except `rr`; `lower3` below does not need `rr`. -/
theorem LowerInputs2.ofLowerInputs3 (I : LowerInputs3)
    (rr : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ d : ℕ, 0 < d → 2 * ((p - 5) * (p - 7) / 24) ≤ d →
      p ∈ S d) : LowerInputs2 :=
  ⟨I.mazur, I.parent, I.dkss5, I.dkss6, I.dkss6_37, I.dkss7, I.khawaja, I.nv, rr⟩

/-- One prime of the case split, as `Paper57.lower_step`, with `lem:RR` replaced by
`rr_examples`. -/
syntax "lower_step3" term : tactic
macro_rules
  | `(tactic| lower_step3 $I) => `(tactic| first
      | (refine examples_proved _ _ ?_ <;> decide)
      | (refine rr_examples _ _ ?_ <;> decide)
      | (refine basechange (d' := 8) ?_ ?_ (LowerInputs3.khawaja $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 7) ?_ ?_ (LowerInputs3.dkss7 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 6) ?_ ?_ (LowerInputs3.dkss6 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 6) ?_ ?_ (LowerInputs3.dkss6_37 $I) <;> decide)
      | (refine basechange (d' := 5) ?_ ?_ (LowerInputs3.dkss5 $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 3) ?_ ?_ (LowerInputs3.parent $I ⟨?_, ?_⟩) <;> decide)
      | (refine basechange (d' := 1) ?_ ?_ (LowerInputs3.mazur $I ⟨?_, ?_⟩) <;> decide)
      | exact (LowerInputs3.nv $I).1
      | exact (LowerInputs3.nv $I).2.1
      | exact (LowerInputs3.nv $I).2.2)

/-- `prop:lower` for the degrees `d ∈ [9, 22]` other than `18, 20, 22`, without `lem:RR`. -/
theorem lower3_basic (I : LowerInputs3) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (h18 : d ≠ 18)
    (h20 : d ≠ 20) (h22' : d ≠ 22) : claimed d ⊆ S d := by
  apply subset_of_list h9 h22
  interval_cases d <;> try omega
  all_goals
    intro p hp
    simp only [lowerList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals lower_step3 I

/-- `prop:lower` for `d ∈ {18, 20, 22}`, without `lem:RR`. -/
theorem lower3_ext (I : LowerInputs3) {d : ℕ} (hd : d = 18 ∨ d = 20 ∨ d = 22) :
    claimed d ⊆ S d := by
  have h9 := lower3_basic I (d := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h10 := lower3_basic I (d := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h11 := lower3_basic I (d := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rcases hd with rfl | rfl | rfl
  all_goals apply subset_of_list (by norm_num) (by norm_num)
  all_goals
    intro p hp
    simp only [lowerList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals first
    | lower_step3 I
    | (refine basechange (d' := 9) ?_ ?_ (h9 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)
    | (refine basechange (d' := 10) ?_ ?_ (h10 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)
    | (refine basechange (d' := 11) ?_ ?_ (h11 ((mem_claimed_iff_lowerList ?_ ?_ _).mpr ?_)) <;> decide)

/-- **`prop:lower` without `lem:RR`**: for `9 ≤ d ≤ 22`, every prime of the right-hand side of
Theorem 1.1 lies in `S d`, assuming only the external results (E) of `LowerInputs3`. -/
theorem lower3 (I : LowerInputs3) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) : claimed d ⊆ S d := by
  by_cases h : d = 18 ∨ d = 20 ∨ d = 22
  · exact lower3_ext I h
  · simp only [not_or] at h
    exact lower3_basic I h9 h22 h.1 h.2.1 h.2.2

end Paper57.Stage2.Examples
