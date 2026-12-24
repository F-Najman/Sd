import Paper57.Stage3.Nonstrange.Inputs

/-!
# Paper 57, Stage 3 (track E): the inputs `NonstrangeInputs` are not contradictory

`inputs_nonempty`: given, for each prime `p` of `largeRows`, a prime `q` with `n ∣ q - 1` for the certified
orders `n` and `q ∤ 6p(p-1)`, the structure `NonstrangeInputs` is inhabited (for `IsStrange = False`, with
trivial spaces, no newforms and runs with `k = 0`). So its fields (F), (M), (E) are jointly satisfiable and the
theorem `nonstrange_strangeOrd` is not vacuous for that reason. The premise holds for `q = aux_prime(p)`
(`degree18/strange_primes.magma`), the auxiliary prime recorded in the archive for every one of the `1488` primes:
`scripts/stage3/E/check_auxprime.py`, log `logs/stage3/E/check_auxprime.log` (checked in Python, not in Lean).
This is a test of the interface, not an input of the main theorem.
-/

namespace Paper57.Stage3.Nonstrange

open Paper57 Paper57.Large

/-- The trivial model: no newforms. -/
def trivialMS (p : ℕ) (χ : DirichletCharacter ℂ p) : MSPlus p χ where
  V := Fin 0 → ℂ
  cusp := ⊥
  hecke := fun _ => 0
  sym := 0
  NF := Empty
  LZero := fun _ => False
  proj := fun _ => 0

theorem inputs_nonempty (qOf : ℕ → ℕ)
    (hq : ∀ r ∈ largeRows, (qOf r.p).Prime ∧ (∀ n ∈ r.cert, n ∣ qOf r.p - 1) ∧
      ¬ qOf r.p ∣ 6 * r.p * (r.p - 1)) :
    Nonempty (NonstrangeInputs (fun _ _ => False)) := by
  let run : ℕ → ℕ → FqRun := fun p _ => ⟨qOf p, 2, 0, 0, 0, 0⟩
  refine ⟨⟨trivialMS, ?_, ?_, ?_, ?_, run, ?_, ?_⟩⟩
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ _ f; exact Empty.elim f
  · intro _ _ _ _ f; exact Empty.elim f
  · intro _ _ _ _ f; exact Empty.elim f
  · intro r hr n hn
    obtain ⟨h1, h2, h3⟩ := hq r hr
    exact ⟨h1, h2 n hn, h3, rfl, Or.inr fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  · intro r hr n hn χ _ _
    refine ⟨ℤ, inferInstance, Int.castRingHom _, Int.castRingHom ℂ, Int.cast_injective, 0, 0, 0, 0, 0, 0,
      Subalgebra.zero_mem _, Subalgebra.zero_mem _, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp
    · rfl
    · rw [LinearMap.range_zero]; rfl
    · intro x; rfl
    · rfl

end Paper57.Stage3.Nonstrange
