import Paper57.Stage3.Kato.Basic

/-!
# Paper 57, Stage 4, track K: the links `FILink37`, `FILink53` as identifications

Review J (`review/2026-12-24-stage3-J-adversarial.md`) found `FILink53` formally equivalent to its
conclusion: from "`t` kills `J_H(ℚ)` at `key53`" one builds an `FILink53` with `e = j = 0`. The reason is
that the identification `e : Pic(X_H) → Pic(X₁(53))` (`H` trivial) and the identification `j` of the target
`J_H^ν(ℚ)` with `J₁(53)(ℚ)` are not required to be injective. `FILink53G` adds exactly these two (M) facts
(true: `X_H = X₁(53)`, and `j` restricts to the identification on `J₁(53)(ℚ)`), and `FILink37G` adds the
injectivity of `e` to `FILink37` (whose `j` is already injective). The forgetful maps give track J's
structures, so `premise37_of`, `premise53_of_core` apply unchanged. These are formally stronger inputs (two
true (M) facts more), not narrower ones: the gain is that the links are no longer satisfied by the zero maps
whenever `t` kills `J_H(ℚ)`, i.e. they are model links in the sense of `TrivKeyLink` (`Keys.lean`).
-/

namespace Paper57.Stage4.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage2.Hecke Paper57.Stage2.Rel Paper57.Stage3.Unify Paper57.Stage3.Kato

variable {X : X1Model} {F : F2Model}

/-- Track J's `FILink37` with the identification `e` injective. Categories: (M) model comparison. -/
structure FILink37G (FD : FIData X F) {R : RedModel X F} (P : X1Pic X) (RP : X1RedPic P R) :
    Type where
  /-- (M) track J's link at `key37` (`Stage3.Kato.FILink37`) -/
  L : FILink37 FD P RP
  /-- (M) the identification `Pic(X_H) → Pic(X₁(37))` is injective (`H` trivial, `X_H = X₁(37)`) -/
  e_inj : Function.Injective L.e

/-- Track J's `FILink53` with the identifications `e` and `j` injective. Categories: (M) model
comparison. -/
structure FILink53G (FD : FIData X F) (P : X1Pic X) (T : HeckeOps P F) : Type where
  /-- (M) track J's link at `key53` (`Stage3.Kato.FILink53`) -/
  L : FILink53 FD P T
  /-- (M) the identification `Pic(X_H) → Pic(X₁(53))` is injective (`H` trivial, `X_H = X₁(53)`) -/
  e_inj : Function.Injective L.e
  /-- (M) `j` restricts to the identification `J₁(53)(ℚ) = J_H^ν(ℚ)` (`ν = 1`), so it is injective on
  `J₁(53)(ℚ)` -/
  j_injOn : Set.InjOn L.j (P.J 53)

/-- `LocalInputs10.premise37` (through `premise37_of`) from `FILink37G`. -/
theorem premise37_ofG {FD : FIData X F} {R : RedModel X F} {P : X1Pic X} {RP : X1RedPic P R}
    (L : FILink37G FD P RP) (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (hRP : X1RedPicLink RP 37) : FD.Premise 37 key37 :=
  premise37_of L.L hD hL hso hRP

/-- `premise53` (through `premise53_of_core`) from `FILink53G`. -/
theorem premise53_ofG {R : RedModel X F} {H : HeckeF2 F} {P : X1Pic X} {RC : RatCusps X}
    {RP : X1RedPic P R} {T : HeckeOps P F} {FD : FIData X F}
    (L : FILink53G FD P T) (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (hN : HeckeNewCore R H P RC RP T) : FD.Premise 53 key53 :=
  premise53_of_core L.L hD hL hso hN

end Paper57.Stage4.Kato
