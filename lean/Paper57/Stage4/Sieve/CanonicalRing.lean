import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import Mathlib.LinearAlgebra.Prod

/-!
# The canonical-ring criterion for nonprincipality

This is the function-field formulation of Lemma 8.1 of paper 56, Lemma 2.10 of
paper 57, and Lemma 2.13 of paper 59. After choosing rational trivializations
of the two line bundles, their section spaces are Riemann–Roch spaces for
divisors `A` and `B` and their tensor product is represented by `A + B`.
The first target is the image of restriction to `U`, canonically the quotient
`L(A)/L(A-U)` by the kernel of restriction. The other targets are
`L(A+B)/(F · L(B))`, one for each section `H`.

Stage 4 track S: copied verbatim (namespace changed, the two trailing `#print axioms` moved to
`Sieve/Axioms.lean`) from Codex's
`NajmanFormalizations/CanonicalRing.lean`
(sha256 `f947c7478189a5b729600058dddbb9c1617299a59829aa2b2a400d843dbdb787`), Lean 4.37.0-rc1, TauCeti `0f7badd`.
-/

namespace Paper57.Stage4.Sieve.CanonicalRing

open TauCeti
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Multiply by a section represented by a rational function. -/
def mulSection {A D E : Divisor k K} (h : D + A ≤ E)
    (s : riemannRochSpace D) : riemannRochSpace A →ₗ[k] riemannRochSpace E :=
  ((LinearMap.mulLeft k (s : K)).domRestrict (riemannRochSpace A)).codRestrict
    (riemannRochSpace E) fun g ↦
      riemannRochSpace_mono h (mul_mem_riemannRochSpace_add s.property g.property)

@[simp] theorem coe_mulSection {A D E : Divisor k K} (h : D + A ≤ E)
    (s : riemannRochSpace D) (g : riemannRochSpace A) :
    ((mulSection h s g : riemannRochSpace E) : K) = (s : K) * (g : K) := rfl

/-- The kernel of restriction to the effective divisor `U`, inside `L(A)`. -/
abbrev vanishing (A U : Divisor k K) : Submodule k (riemannRochSpace A) :=
  (riemannRochSpace (A - U)).submoduleOf (riemannRochSpace A)

/-- The subspace `F · L(B)` of `L(A+B)`. -/
def multipleSpace {A B T : Divisor k K} (hT : 0 ≤ T)
    (f : riemannRochSpace (A - T)) : Submodule k (riemannRochSpace (A + B)) :=
  (mulSection (A := B) (D := A - T) (add_le_add_left (sub_le_self A hT) B) f).range

/-- The joint restriction and multiplication map of the canonical-ring criterion. -/
def criterionMap {ι : Type*} {A B T : Divisor k K} (U : Divisor k K) (hT : 0 ≤ T)
    (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T)) :
    riemannRochSpace A →ₗ[k]
      (riemannRochSpace A ⧸ vanishing A U) ×
      (ι → riemannRochSpace (A + B) ⧸ multipleSpace (B := B) hT f) :=
  (vanishing A U).mkQ.prod <| LinearMap.pi fun i ↦
    (multipleSpace (B := B) hT f).mkQ.comp
      (mulSection (by simpa [add_comm] using add_le_add_right (sub_le_self B hT) A) (H i))

@[simp] theorem criterionMap_fst {ι : Type*} {A B T U : Divisor k K}
    (hT : 0 ≤ T) (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T))
    (g : riemannRochSpace A) :
    (criterionMap U hT f H g).1 = (vanishing A U).mkQ g := rfl

@[simp] theorem criterionMap_snd {ι : Type*} {A B T U : Divisor k K}
    (hT : 0 ≤ T) (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T))
    (g : riemannRochSpace A) (i : ι) :
    (criterionMap U hT f H g).2 i = (multipleSpace (B := B) hT f).mkQ
      (mulSection (by simpa [add_comm] using add_le_add_right (sub_le_self B hT) A) (H i) g) :=
  rfl

/-- The two components detect vanishing on `U` and divisibility by `F`
within the section space in exactly the sense used in the paper. -/
theorem criterionMap_eq_zero_iff {ι : Type*} {A B T U : Divisor k K} (hT : 0 ≤ T)
    (f : riemannRochSpace (A - T)) (H : ι → riemannRochSpace (B - T))
    (g : riemannRochSpace A) :
    criterionMap U hT f H g = 0 ↔
      (g : K) ∈ riemannRochSpace (A - U) ∧
        ∀ i, ∃ b : riemannRochSpace B, (f : K) * b = (H i : K) * g := by
  constructor
  · intro hz
    refine ⟨(Submodule.Quotient.mk_eq_zero (vanishing A U)).mp (congrArg Prod.fst hz), ?_⟩
    intro i
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero
      (multipleSpace (B := B) hT f)).mp (congrFun (congrArg Prod.snd hz) i)
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨hU, hH⟩
    apply Prod.ext
    · exact (Submodule.Quotient.mk_eq_zero _).mpr hU
    · funext i
      obtain ⟨b, hb⟩ := hH i
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, Subtype.ext hb⟩

/-- Injectivity in the canonical-ring criterion forces `ℓ(T-U) = 0`. A family
indexed by the unit type gives the single-section version. -/
theorem dim_sub_eq_zero_of_injective {ι : Type*} (hK : IsFunctionField k K)
    {A B T U : Divisor k K} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (f : riemannRochSpace (A - T)) (hf : f ≠ 0)
    (H : ι → riemannRochSpace (B - T))
    (hinj : Function.Injective (criterionMap U hT f H)) : (T - U).dim = 0 := by
  apply (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hK _).mpr
  apply le_antisymm _ bot_le
  intro x hx
  have hxF : (f : K) * x ∈ riemannRochSpace (A - U) := by
    simpa [sub_add_sub_cancel] using mul_mem_riemannRochSpace_add f.property hx
  let g : riemannRochSpace A :=
    ⟨(f : K) * x, riemannRochSpace_mono (sub_le_self A hU) hxF⟩
  have hg : criterionMap U hT f H g = 0 := by
    refine (criterionMap_eq_zero_iff hT f H g).mpr ⟨hxF, fun i ↦ ?_⟩
    have hxH : (H i : K) * x ∈ riemannRochSpace B := by
      apply riemannRochSpace_mono (sub_le_self B hU)
      simpa [sub_add_sub_cancel] using mul_mem_riemannRochSpace_add (H i).property hx
    exact ⟨⟨_, hxH⟩, mul_left_comm _ _ _⟩
  have hgz : g = 0 := hinj (hg.trans (map_zero _).symm)
  exact (mul_eq_zero.mp (congrArg Subtype.val hgz)).resolve_left
    (fun hz ↦ hf (Subtype.ext hz))

/-- In equal degree the criterion rules out a principal divisor. -/
theorem not_principal_sub_of_injective {ι : Type*} (hK : IsFunctionField k K)
    {A B T U : Divisor k K} (hT : 0 ≤ T) (hU : 0 ≤ U) (hdeg : T.degree = U.degree)
    (f : riemannRochSpace (A - T)) (hf : f ≠ 0)
    (H : ι → riemannRochSpace (B - T))
    (hinj : Function.Injective (criterionMap U hT f H)) :
    ¬ ∃ z : Kˣ, Divisor.principal hK z = T - U := by
  have hz := dim_sub_eq_zero_of_injective hK hT hU f hf H hinj
  have hdeg' : (T - U).degree = 0 := by simpa [map_sub] using sub_eq_zero.mpr hdeg
  rw [← riemannRochSpace_ne_bot_iff_exists_principal_eq_of_degree_eq_zero hK hdeg']
  exact not_not_intro ((Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hK _).mp hz)

end

end Paper57.Stage4.Sieve.CanonicalRing
