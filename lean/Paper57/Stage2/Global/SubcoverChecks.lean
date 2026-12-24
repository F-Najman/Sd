import Paper57.Stage2.Global.Delta

/-!
# Paper 57, Stage 2 (track C): the finite arithmetic of `lem:subcover` and `prop:subcover`

All by `decide` (kernel evaluation). For `(p, h, r) ∈ {(97, 4, 3), (101, 5, 2), (193, 8, 2)}`,
`H̃` is the preimage in `(ℤ/pℤ)^×` of the subgroup `H ⊆ Δ(p)` of order `h`, i.e. the subgroup of
order `2h` of the cyclic group `(ℤ/pℤ)^×`: the classes `b` with `b^{2h} ≡ 1 (mod p)`.

* `frob_check` (the check of the proof of `lem:subcover`): for `q = 2^j`, `1 ≤ j ≤ r`, there are no
  `b ∈ H̃` and integers `t` with `t² ≤ 4q` and `b² - t b + q ≡ 0 (mod p)`. (Here `|t| ≤ 6`, as
  `4q ≤ 32`; `t = i - 6` with `i < 13`.)
* `cusp_check`: `2^k ∉ H̃` for `1 ≤ k ≤ r` (the order of `2` in `(ℤ/pℤ)^×/H̃` exceeds `r`; it is
  `6, 10, 6`).
* `gen_check`: `σ = 5, 2, 5` generates `Δ(p)` (`ordDelta p σ = (p-1)/2`), `p ∤ σ`.
* `num_check`: `h = (p-1)/(2 str(p))` with `str = strTable p = 12, 10, 12` (`[DSt, Table 2]`),
  `4d < (p²-1)/120 ≤ gon`, `2d < (p-1)/2`, `p² > 720 d + 1`, `p > 3d + 1`, and the divisors
  `d'` of `d` divisible by `h` are `h` and `d`.
-/

namespace Paper57.Stage2.Global

open Paper57

/-- The data `(d, p, h, r, σ, e)` of `prop:subcover`: `d`, `p`, `#H = h`, `r = d/h`, a generator
`σ` of `Δ(p)`, and `e` with `str(p) = 2e`. -/
def subcoverData : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(12, 97, 4, 3, 5, 6), (10, 101, 5, 2, 2, 5), (16, 193, 8, 2, 5, 6)]

set_option maxRecDepth 100000 in
/-- The arithmetic check of `lem:subcover` at `(p, h, r)`. -/
theorem frob_check : ∀ t ∈ subcoverData, ∀ j ∈ List.range' 1 t.2.2.2.1, ∀ b < t.2.1,
    b ^ (2 * t.2.2.1) % t.2.1 = 1 → ∀ i : ℕ, i < 13 → (((i : ℤ) - 6) ^ 2 ≤ 4 * 2 ^ j) →
      ((b : ℤ) ^ 2 - ((i : ℤ) - 6) * b + 2 ^ j) % (t.2.1 : ℤ) ≠ 0 := by
  decide

/-- The non-rational cusps of `X_H` modulo `2` have degree `> r`. -/
theorem cusp_check : ∀ t ∈ subcoverData, ∀ k ∈ List.range' 1 t.2.2.2.1,
    (2 ^ k) ^ (2 * t.2.2.1) % t.2.1 ≠ 1 := by
  decide

/-- `σ` generates `Δ(p)`. -/
theorem gen_check : ∀ t ∈ subcoverData, ¬ t.2.1 ∣ t.2.2.2.2.1 ∧
    ordDelta t.2.1 t.2.2.2.2.1 = (t.2.1 - 1) / 2 := by
  decide

set_option maxRecDepth 100000 in
/-- The numerical facts used in `prop:subcover`. -/
theorem num_check : ∀ t ∈ subcoverData,
    t.2.1.Prime ∧ t.2.1 < 10 ^ 5 ∧ 0 < t.1 ∧ 5 ≤ t.2.1 ∧ 2 * strTable t.2.1 = 4 * t.2.2.2.2.2 ∧
    (t.2.1 - 1) / (2 * strTable t.2.1) = t.2.2.1 ∧ t.1 / t.2.2.1 = t.2.2.2.1 ∧ t.2.2.2.1 ≤ 3 ∧
    120 * (4 * t.1) < t.2.1 ^ 2 - 1 ∧ 2 * t.1 < (t.2.1 - 1) / 2 ∧ 720 * t.1 + 1 < t.2.1 ^ 2 ∧
    3 * t.1 + 1 < t.2.1 ∧ t.2.1 ∉ mazurPrimes ∧
    ∀ d' ∈ List.range (t.1 + 1), d' ∣ t.1 → t.2.2.1 ∣ d' → d' = t.2.2.1 ∨ d' = t.1 := by
  decide

end Paper57.Stage2.Global

namespace Paper57.Stage2.Global

set_option maxRecDepth 100000 in
/-- Every class modulo `p` is `±σ^k` (`σ` generates `Δ(p)`), at the three primes. -/
theorem gen_surj_check : ∀ t ∈ subcoverData, ∀ a < t.2.1, 0 < a →
    ∃ k < t.2.1, t.2.2.2.2.1 ^ k % t.2.1 = a ∨ (t.2.2.2.2.1 ^ k + a) % t.2.1 = 0 := by
  decide

/-- The strange characters modulo `p` have order `2e` (`[DSt, Table 2]`, transcribed in
`strangeRaw`). -/
theorem strange_order_check : ∀ t ∈ subcoverData,
    (strangeRaw.lookup t.2.1).getD [] = [2 * t.2.2.2.2.2] ∧ 0 < t.2.2.2.2.2 := by
  decide

end Paper57.Stage2.Global
