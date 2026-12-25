import Paper57.Stage4.Sieve.CanonicalRing

/-!
# Paper 57, Stage 4, track S: `lem:mult` in kernel form, without the degree hypothesis

Paper: `sections/02_notation.tex`, `lem:mult` (the manuscript source at `b887569`, lines 125-133).

Over TauCeti's algebraic function fields (`TauCeti.IsFunctionField k K`, places `Place k K`, divisors
`Divisor k K = Place k K →₀ ℤ`, Riemann–Roch spaces `riemannRochSpace D`, principal divisors
`Divisor.principal hK z` for `z : Kˣ`):

* `not_principal_of_ker`: the paper's proof of `lem:mult`. With `0 ≠ f ∈ L(A - T)`,
  `H i ∈ L(B - T)`, `U ≥ 0`: if every `g ∈ L(A)` with `g ∈ L(A - U)` (`g|_U = 0`) and
  `H i · g ∈ f · L(B)` for all `i` is `0`, then `T - U` is not principal. (Codex's
  `CanonicalRing.not_principal_sub_of_injective` proves this through Riemann–Roch in degree `0`
  and needs `deg T = deg U`; the direct proof here does not.) Note the naming: `T` is the paper's
  `U` (the zeros imposed on `F` and `H`), and `U` is the paper's `V`.
* `ker_of_injective`, `injective_of_ker`: the kernel condition is equivalent to the injectivity of
  Codex's map `CanonicalRing.criterionMap U hT f H`, i.e. of the map
  `G ↦ (G|_V, G H mod F · H⁰(X, 𝓜))` of `lem:mult`.
* `not_principal_of_injective`: `lem:mult` exactly as in the paper (without `deg T = deg U`).
-/

namespace Paper57.Stage4.Sieve

open TauCeti

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **`lem:mult`, kernel form** (the paper's proof, `02_notation.tex:131-133`). -/
theorem not_principal_of_ker (hK : IsFunctionField k K) {ι : Type*} (A B T U : Divisor k K)
    (hU : 0 ≤ U) (f : K) (hf0 : f ≠ 0) (hf : f ∈ riemannRochSpace (A - T)) (H : ι → K)
    (hH : ∀ i, H i ∈ riemannRochSpace (B - T))
    (hker : ∀ g ∈ riemannRochSpace A, g ∈ riemannRochSpace (A - U) →
      (∀ i, ∃ b ∈ riemannRochSpace B, f * b = H i * g) → g = 0) :
    ¬ ∃ z : Kˣ, Divisor.principal hK z = T - U := by
  rintro ⟨z, hz⟩
  have hz0 : (z : K) ≠ 0 := z.ne_zero
  have hzi : (z : K)⁻¹ ≠ 0 := inv_ne_zero hz0
  have hord : ∀ P : Place k K, P.ord (z : K)⁻¹ = U.coeff P - T.coeff P := by
    intro P
    have := Divisor.coeff_principal hK z P
    rw [hz, AlgebraicGeometry.WeilDivisor.coeff_sub] at this
    rw [P.ord_inv, ← this]; ring
  set g := f * (z : K)⁻¹ with hgdef
  have hg0 : g ≠ 0 := mul_ne_zero hf0 hzi
  have hf' := (mem_riemannRochSpace_iff_neg_le_ord hf0).1 hf
  have hgU : g ∈ riemannRochSpace (A - U) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hg0]
    intro P
    rw [hgdef, P.ord_mul hf0 hzi, hord P]
    have := hf' P
    simp only [AlgebraicGeometry.WeilDivisor.coeff_sub] at this ⊢
    omega
  have hgA : g ∈ riemannRochSpace A := riemannRochSpace_mono (sub_le_self A hU) hgU
  apply hg0
  refine hker g hgA hgU fun i => ⟨H i * (z : K)⁻¹, ?_, by rw [hgdef]; ring⟩
  by_cases hH0 : H i = 0
  · rw [hH0, zero_mul]; exact Submodule.zero_mem _
  have hHi := (mem_riemannRochSpace_iff_neg_le_ord hH0).1 (hH i)
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hH0 hzi)]
  intro P
  rw [P.ord_mul hH0 hzi, hord P]
  have h1 := hHi P
  have h2 : (0 : ℤ) ≤ U.coeff P := hU P
  simp only [AlgebraicGeometry.WeilDivisor.coeff_sub] at h1 ⊢
  omega

open CanonicalRing in
/-- The kernel condition of `not_principal_of_ker` implies the injectivity of Codex's
`criterionMap` (the map of `lem:mult`). -/
theorem injective_of_ker {ι : Type*} {A B T U : Divisor k K} (hT : 0 ≤ T)
    (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T))
    (hker : ∀ g ∈ riemannRochSpace A, g ∈ riemannRochSpace (A - U) →
      (∀ i, ∃ b ∈ riemannRochSpace B, (f : K) * b = (H i : K) * g) → g = 0) :
    Function.Injective (criterionMap U hT f H) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  obtain ⟨hgU, hgH⟩ := (criterionMap_eq_zero_iff hT f H g).1 hg
  apply Subtype.ext
  refine hker g g.property hgU fun i => ?_
  obtain ⟨b, hb⟩ := hgH i
  exact ⟨b, b.property, hb⟩

open CanonicalRing in
/-- Conversely, injectivity of `criterionMap` gives the kernel condition. -/
theorem ker_of_injective {ι : Type*} {A B T U : Divisor k K} (hT : 0 ≤ T)
    (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T))
    (hinj : Function.Injective (criterionMap U hT f H)) :
    ∀ g ∈ riemannRochSpace A, g ∈ riemannRochSpace (A - U) →
      (∀ i, ∃ b ∈ riemannRochSpace B, (f : K) * b = (H i : K) * g) → g = 0 := by
  intro g hg hgU hgH
  have h0 : criterionMap U hT f H ⟨g, hg⟩ = 0 :=
    (criterionMap_eq_zero_iff hT f H ⟨g, hg⟩).2
      ⟨hgU, fun i => by obtain ⟨b, hb, hb'⟩ := hgH i; exact ⟨⟨b, hb⟩, hb'⟩⟩
  have := hinj (h0.trans (map_zero _).symm)
  simpa using congrArg Subtype.val this

open CanonicalRing in
/-- **`lem:mult` as stated in the paper**, over TauCeti's function fields: if the map
`G ↦ (G|_V, G H mod F · H⁰(X, 𝓜))` (`criterionMap`) is injective, `B = T - U` is not principal.
No degree hypothesis. -/
theorem not_principal_of_injective (hK : IsFunctionField k K) {ι : Type*} {A B T U : Divisor k K}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (f : riemannRochSpace (A - T)) (hf : f ≠ 0)
    (H : ι → riemannRochSpace (B - T)) (hinj : Function.Injective (criterionMap U hT f H)) :
    ¬ ∃ z : Kˣ, Divisor.principal hK z = T - U :=
  not_principal_of_ker hK A B T U hU f (fun h => hf (Subtype.ext h)) f.property (fun i => H i)
    (fun i => (H i).property) (ker_of_injective hT f H hinj)

end

end Paper57.Stage4.Sieve
