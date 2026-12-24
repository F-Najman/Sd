import Paper57.Stage2.Bound.Rank
import Paper57.Stage2.Bound.Admissible
import Paper57.Stage2.Global.Large2

/-!
# Paper 57, Stage 2 (track C2): `cor:bound` from narrower inputs

Manuscript `Overleaf manuscript` c179ab2, `sections/04_global.tex`, Section 4.1: `lem:intersection`,
`prop:dyadic` (with `lem:onecusp`, `lem:dyadic`), `cor:bound`, `table:bound`.

Track C's `LargeInputs2 I` has the broad (O) field
`corBound : ∀ d, 11 ≤ d → d ≤ 22 → ∀ p ∈ S d, p ≤ boundB d ∧ (10 ^ 5 < p → p ∈ largePrimes d)`.
Here it is derived (`corBound_of`) from `CorBoundInputs`:

* `WindIndep p m` (abstract datum): for the prime `p`, with `𝕋 ⊆ End J₀(p)` the Hecke algebra,
  `e ∈ H₁(X₀(p), ℚ)` the winding element, the elements `T₁e, …, T_m e` are linearly independent in
  `𝕋e / 2𝕋e`.
* `intersection` (E/O): `lem:intersection` for `ℓ = 2` (`[DKSS, Lemma 6.7]` plus the paper's step
  `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)`).
* `dyadic` (O): `prop:dyadic` for `ℓ = 2`, `m = 2d` (the paper's new argument, with `lem:onecusp`,
  `lem:dyadic`, `lem:torsion` a)).
* `hasse` (E): `HasseWaterhouse2` (Hasse's bound and the supersingular traces in characteristic 2).

The (F) parts are proved: the rank computations (`rank_bound`, `Rank.lean`) and the enumeration of
the `2`-admissible primes (`admissible_bound`, `Admissible.lean`, resting on `hasse`).

`LargeInputs3 I` is `LargeInputs2 I` with `corBound` replaced by `C : CorBoundInputs`, and
`LargeInputs3.toLargeInputs2` proves `corBound`. `Inputs3` / `main₃` give Theorem 1.1.
-/

namespace Paper57.Stage2.Bound

open Paper57 Paper57.Large Paper57.Stage2.Global

/-- The inputs of `cor:bound` beyond the (F) computations. -/
structure CorBoundInputs : Type where
  /-- Abstract datum: `WindIndep p m` means that for `J₀(p)`, with `𝕋 ⊆ End J₀(p)` the Hecke
  algebra generated over `ℤ` by the `T_n` and `e ∈ H₁(X₀(p), ℚ)` the winding element (the class
  of the path from `0` to `i∞`), the elements `T₁e, …, T_m e` are linearly independent in
  `𝕋e / 2𝕋e` (Section 4.1). -/
  WindIndep : ℕ → ℕ → Prop
  /-- (E/O) `lem:intersection` for `ℓ = 2`: let `m ≥ 1`, let `M > m` be an odd prime, let
  `p > 2mM` be a prime and `u ∈ ℤ/M` with `pu ≡ 1 (mod M)`; if the `m × (M-1)` matrix
  `(ε_M(na) - ε_M(nu/a))_{1 ≤ n ≤ m, a ∈ (ℤ/M)^×}` has rank `m` modulo `2`, then
  `T₁e, …, T_m e` are linearly independent in `𝕋e/2𝕋e`. (Proof in the paper: `[DKSS, Lemma 6.7]`
  identifies the entries with intersection numbers of `L_n e` with modular symbols `{0, a/M}`, and
  `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)`.) -/
  intersection : ∀ m M p : ℕ, 1 ≤ m → M.Prime → M ≠ 2 → m < M → p.Prime → 2 * m * M < p →
    ∀ u : ZMod M, (p : ZMod M) * u = 1 → EpsRankFull 2 M m u → WindIndep p m
  /-- (O) `prop:dyadic` for `ℓ = 2` (so `m = 2d`): let `d ≥ 1` and let `p ≠ 2` be a prime such
  that `T₁e, …, T_{2d} e` are linearly independent in `𝕋e/2𝕋e`; if `p ∈ S(d)`, then `p` is
  `2`-admissible for `d`. -/
  dyadic : ∀ d p : ℕ, 1 ≤ d → p.Prime → p ≠ 2 → WindIndep p (2 * d) → p ∈ S d → Admissible2 d p
  /-- (E) Hasse's bound and the supersingular traces over `𝔽_{2^f}` (`HasseWaterhouse2`). -/
  hasse : HasseWaterhouse2

/-- `2mM` for `m = 2d`, `M = modM d` (Table `table:bound`) is at most `B(d)` and below `10^5`. -/
theorem cutoff_le (d : ℕ) (h11 : 11 ≤ d) (h22 : d ≤ 22) :
    2 * (2 * d) * modM d ≤ boundB d ∧ 2 * (2 * d) * modM d < 10 ^ 5 := by
  interval_cases d <;> simp [modM, boundB]

/-- The composite of `intersection` and `dyadic` that is used: for `11 ≤ d ≤ 22`, a prime
`p > 2mM` (`m = 2d`, `M = modM d`) in `S(d)` is `2`-admissible for `d`. The datum `WindIndep` is
only an intermediate. -/
theorem CorBoundInputs.admissible (C : CorBoundInputs) {d p : ℕ} (h11 : 11 ≤ d) (h22 : d ≤ 22)
    (hgt : 2 * (2 * d) * modM d < p) (hpS : p ∈ S d) : Admissible2 d p := by
  have hp : p.Prime := hpS.1
  have hM : (modM d).Prime := modM_prime d
  have hM' : modM d = 157 ∨ modM d = 229 := by unfold modM; split_ifs <;> simp
  have hpM : (p : ZMod (modM d)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq hM hp).mp h0
    have : modM d ≤ 2 * (2 * d) * modM d :=
      Nat.le_mul_of_pos_left (modM d) (show 0 < 2 * (2 * d) by omega)
    omega
  have : Fact (modM d).Prime := ⟨hM⟩
  have hpu : (p : ZMod (modM d)) * (p : ZMod (modM d))⁻¹ = 1 := mul_inv_cancel₀ hpM
  have hrank : EpsRankFull 2 (modM d) (2 * d) (p : ZMod (modM d))⁻¹ := by
    have := rank_bound d h11 h22 (Units.mk0 _ (inv_ne_zero hpM))
    simpa using this
  have hW := C.intersection (2 * d) (modM d) p (by omega) hM (by omega) (by omega) hp hgt _ hpu
    hrank
  have hp2 : p ≠ 2 := by
    rcases hM' with h | h <;> rw [h] at hgt <;> omega
  exact C.dyadic d p (by omega) hp hp2 hW hpS

/-- `cor:bound` (Corollary 4.7 with `table:bound`) from `CorBoundInputs`: for `11 ≤ d ≤ 22` and
`p ∈ S(d)`, `p ≤ B(d)`, and if `p > 10^5`, then `p ∈ largePrimes d`. This is exactly the type of the
field `corBound` of `LargeInputs` and `LargeInputs2`. -/
theorem corBound_of (C : CorBoundInputs) :
    ∀ d, 11 ≤ d → d ≤ 22 → ∀ p ∈ S d, p ≤ boundB d ∧ (10 ^ 5 < p → p ∈ largePrimes d) := by
  intro d h11 h22 p hpS
  have hcut := cutoff_le d h11 h22
  rcases le_or_gt p (2 * (2 * d) * modM d) with hle | hgt
  · exact ⟨hle.trans hcut.1, fun h => by omega⟩
  · exact admissible_bound C.hasse h11 h22 hpS.1 (C.admissible h11 h22 hgt hpS)

/-- Non-degeneracy of the datum: in any `CorBoundInputs`, `WindIndep` is not identically false;
e.g. `WindIndep 8167 26` holds (from `intersection` and the kernel-checked rank for `M = 157`,
as `8167 > 2 · 26 · 157 = 8164` is prime). So `WindIndep := fun _ _ => False` cannot be used. -/
theorem CorBoundInputs.windIndep_8167 (C : CorBoundInputs) : C.WindIndep 8167 26 := by
  have hp : Nat.Prime 8167 := by norm_num
  have hpM : ((8167 : ℕ) : ZMod 157) ≠ 0 := by decide
  have : Fact (Nat.Prime 157) := ⟨nat_prime_157⟩
  have hpu : ((8167 : ℕ) : ZMod 157) * ((8167 : ℕ) : ZMod 157)⁻¹ = 1 := mul_inv_cancel₀ hpM
  have hrank : EpsRankFull 2 157 26 ((8167 : ℕ) : ZMod 157)⁻¹ := by
    have := rank157 (Units.mk0 _ (inv_ne_zero hpM))
    simpa using this
  exact C.intersection 26 157 8167 (by omega) nat_prime_157 (by omega) (by omega) hp (by omega)
    _ hpu hrank

/-- Track C's `LargeInputs2 I` with the field `corBound` replaced by `C : CorBoundInputs`. -/
structure LargeInputs3 (I : GlobalCore2) : Type where
  /-- (E) as `LargeInputs.oesterle` (`[DKSS, Theorem 6.1]`). -/
  oesterle : ∀ d : ℕ, 3 ≤ d → ∀ p : ℕ, p.Prime → ((3 : ℝ) ^ ((d : ℝ) / 2) + 1) ^ 2 < (p : ℝ) →
    p ∉ S d
  /-- The inputs of `cor:bound`: (E/O) `lem:intersection`, (O) `prop:dyadic`, (E) Hasse and
  Waterhouse, and the datum `WindIndep`. -/
  C : CorBoundInputs
  /-- (F, resting on `lem:nonstrange` (O)) as `LargeInputs2.nonstrange`. -/
  nonstrange : ∀ r ∈ largeRows, ∀ n ∈ r.cert, ¬ StrangeOrd I.toGlobalCoreBase r.p n

/-- `LargeInputs2` from `LargeInputs3`: `corBound` is `corBound_of`. -/
def LargeInputs3.toLargeInputs2 {I : GlobalCore2} (L : LargeInputs3 I) : LargeInputs2 I where
  oesterle := L.oesterle
  corBound := corBound_of L.C
  nonstrange := L.nonstrange

/-- All the inputs, with `cor:bound` replaced by `CorBoundInputs`. -/
structure Inputs3 : Type 1 where
  lower : LowerInputs
  core : GlobalCore2
  large : LargeInputs3 core
  loc : LocalInputs

/-- Track C's `Inputs2` from `Inputs3`. -/
def Inputs3.toInputs2 (I : Inputs3) : Inputs2 :=
  ⟨I.lower, I.core, I.large.toLargeInputs2, I.loc⟩

/-- Theorem 1.1 (the printed equalities) from `Inputs3`. -/
theorem main₃ (I : Inputs3) :
    S 9 = P 31 ∧ S 11 = P 31 ∧
    S 10 = P 37 ∧ S 13 = P 37 ∧ S 16 = P 37 ∧
    S 12 = P 37 ∪ {43} ∧ S 15 = P 37 ∪ {43} ∧
    S 14 = P 43 ∧ S 17 = P 43 ∧ S 18 = P 43 ∧ S 19 = P 43 ∧
    S 20 = P 47 ∪ {61} ∧
    S 21 = P 47 ∧
    S 22 = P 53 ∪ {67} :=
  main₂ I.toInputs2

end Paper57.Stage2.Bound
