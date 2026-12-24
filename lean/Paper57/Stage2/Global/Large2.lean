import Paper57.Stage2.Global.Subcover
import Paper57.Large
import Paper57.Main

/-!
# Paper 57, Stage 2 (track C): `LargeInputs` with the character facts proved

`LargeInputs2 I` has the fields `oesterle`, `corBound` and `nonstrange` of `Paper57.LargeInputs`
(unchanged in content), with `Strange p n` *defined* as "there is a strange Dirichlet character
modulo `p` of order `n`" (`GlobalCoreBase.IsStrange`). `LargeInputs2.toLargeInputs` proves the
(M) fields `strange_dvd` and `str_dvd` (`Characters.lean`).

`Inputs2` bundles `LowerInputs`, `GlobalCore2`, `LargeInputs2` and `LocalInputs`, and
`Inputs2.toInputs` gives Stage 1's `Inputs`, so Theorem 1.1 (`Paper57.mem_S_iff`) follows.
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Large

/-- `Strange p n`: there is a strange character modulo `p` of order `n`. -/
def StrangeOrd (I : GlobalCoreBase) (p n : ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ p, I.IsStrange p χ ∧ orderOf χ = n

/-- The inputs of `prop:large` beyond `GlobalCore2`: as `Paper57.LargeInputs`, without the (M)
fields `strange_dvd`, `str_dvd` and the datum `Strange`. -/
structure LargeInputs2 (I : GlobalCore2) : Type where
  /-- (E) as `LargeInputs.oesterle` (`[DKSS, Theorem 6.1]`). -/
  oesterle : ∀ d : ℕ, 3 ≤ d → ∀ p : ℕ, p.Prime → ((3 : ℝ) ^ ((d : ℝ) / 2) + 1) ^ 2 < (p : ℝ) →
    p ∉ S d
  /-- (O) as `LargeInputs.corBound` (`cor:bound`). -/
  corBound : ∀ d, 11 ≤ d → d ≤ 22 → ∀ p ∈ S d, p ≤ boundB d ∧ (10 ^ 5 < p → p ∈ largePrimes d)
  /-- (F, resting on `lem:nonstrange` (O)) as `LargeInputs.nonstrange`, for the defined
  `Strange`. -/
  nonstrange : ∀ r ∈ largeRows, ∀ n ∈ r.cert, ¬ StrangeOrd I.toGlobalCoreBase r.p n

/-- `LargeInputs` from `LargeInputs2`: `strange_dvd` and `str_dvd` are proved. -/
noncomputable def LargeInputs2.toLargeInputs {I : GlobalCore2} (L : LargeInputs2 I) :
    LargeInputs I.toGlobalCore where
  oesterle := L.oesterle
  corBound := L.corBound
  Strange := StrangeOrd I.toGlobalCoreBase
  strange_dvd := by
    rintro p n hp h5 ⟨χ, hχ, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    exact even_orderOf_dvd (by omega) (I.strange_even p χ hχ)
  str_dvd := by
    intro p hp h5 k hk
    have : Fact p.Prime := ⟨hp⟩
    exact strOf_dvd _ (fun χ hχ => hk _ ⟨χ, hχ, rfl⟩)
  nonstrange := L.nonstrange

/-- All the inputs, with Section 4 replaced by `GlobalCore2` and `LargeInputs2`. -/
structure Inputs2 : Type 1 where
  lower : LowerInputs
  core : GlobalCore2
  large : LargeInputs2 core
  loc : LocalInputs

/-- Stage 1's `Inputs` from `Inputs2`. -/
noncomputable def Inputs2.toInputs (I : Inputs2) : Inputs :=
  ⟨I.lower, I.core.toGlobalCore, I.large.toLargeInputs, I.loc⟩

/-- Theorem 1.1 (membership form) from `Inputs2`. -/
theorem mem_S_iff₂ (I : Inputs2) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ S d ↔ p ∈ claimed d :=
  mem_S_iff I.toInputs h9 h22 p

/-- Theorem 1.1 (the printed equalities) from `Inputs2`. -/
theorem main₂ (I : Inputs2) :
    S 9 = P 31 ∧ S 11 = P 31 ∧
    S 10 = P 37 ∧ S 13 = P 37 ∧ S 16 = P 37 ∧
    S 12 = P 37 ∪ {43} ∧ S 15 = P 37 ∪ {43} ∧
    S 14 = P 43 ∧ S 17 = P 43 ∧ S 18 = P 43 ∧ S 19 = P 43 ∧
    S 20 = P 47 ∪ {61} ∧
    S 21 = P 47 ∧
    S 22 = P 53 ∪ {67} :=
  main I.toInputs

end Paper57.Stage2.Global
