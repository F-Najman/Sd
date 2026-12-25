import Paper57.Defs
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import Paper57.Stage2.Interface

/-!
# Paper 57, Stage 4: the moduli point of a witness on Tau Ceti's `Y₁(p)`

For a witness `w = (K, E, P)` of `PointOfOrder d p` (frozen in `Paper57/Defs.lean`) with
`p ≥ 4`, the pair `(E, P)` is a point of exact order `p` on an elliptic curve over `K`, so its Tate normal form
coefficients give a `K`-point of Tau Ceti's modular curve `Y₁(p)`
(`TauCeti.AlgebraicGeometry.UniversalTate.yOne`, the subscheme of `Spec ℤ[A, B][Δ⁻¹]` over which `(0, 0)` has exact
order `p` on the universal Tate normal form; `yOnePointsEquiv`, `exactOrderQuotientEquivTateNormalForm`). By
mathlib's `Scheme.SpecToEquivOfField`, this `K`-point is a point `x` of `Y₁(p)` with an embedding `κ(x) → K`.
-/

namespace Paper57.Stage4.Geom

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

variable {d p : ℕ}

/-- The pointed Weierstrass curve `(E, P)` of a witness. -/
def pointed (w : PointOfOrder d p) : PointedWeierstrassCurve w.K := ⟨w.E, w.P⟩

/-- `(E, P)` lies in Tau Ceti's set of pointed curves of exact order `p`. -/
theorem pointed_mem (w : PointOfOrder d p) : pointed w ∈ PointedWeierstrassCurve.exactOrder w.K p :=
  (PointedWeierstrassCurve.mem_exactOrder_iff (pointed w)).mpr ⟨w.instElliptic, w.addOrderOf_eq⟩

/-- The Tate normal form coefficients `(a, b)` of a witness (`p ≥ 4`). -/
noncomputable def tate (hp : 4 ≤ p) (w : PointOfOrder d p) :
    PointedWeierstrassCurve.tateNormalFormExactOrder w.K p :=
  ⟨(pointed w).tateNormalFormCoeffs,
    PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hp (pointed_mem w)⟩

/-- **The moduli point of a witness**: the `K`-point `Spec K ⟶ Y₁(p)` of Tau Ceti's modular curve given by the
Tate normal form of `(E, P)`. -/
noncomputable def yOnePoint (hp : 4 ≤ p) (w : PointOfOrder d p) :
    Spec (CommRingCat.of w.K) ⟶ UniversalTate.yOne.{0} p :=
  haveI : NeZero p := ⟨by omega⟩
  (UniversalTate.yOnePointsEquiv w.K p).symm (tate hp w)

/-- The point `x` of `Y₁(p)` under the moduli point of a witness, with the embedding `κ(x) → K`. -/
noncomputable def modPair (hp : 4 ≤ p) (w : PointOfOrder d p) :
    Σ x : UniversalTate.yOne.{0} p, (UniversalTate.yOne.{0} p).residueField x ⟶ CommRingCat.of w.K :=
  Scheme.SpecToEquivOfField w.K _ (yOnePoint hp w)

/-- The point of `Y₁(p)` of a witness. -/
noncomputable def modPt (hp : 4 ≤ p) (w : PointOfOrder d p) : UniversalTate.yOne.{0} p := (modPair hp w).1

/-- The embedding `κ(x) →+* K` of the residue field of the point of a witness. -/
noncomputable def resEmb (hp : 4 ≤ p) (w : PointOfOrder d p) :
    (UniversalTate.yOne.{0} p).residueField (modPt hp w) →+* w.K :=
  (modPair hp w).2.hom

theorem resEmb_injective (hp : 4 ≤ p) (w : PointOfOrder d p) : Function.Injective (resEmb hp w) :=
  (resEmb hp w).injective

/-- The residue field of the point of a witness has characteristic `0` (it embeds in `K`). -/
theorem charZero_res (hp : 4 ≤ p) (w : PointOfOrder d p) :
    CharZero ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) :=
  (RingHom.charZero_iff (resEmb_injective hp w)).mpr inferInstance

section Degree

variable (hp : 4 ≤ p) (w : PointOfOrder d p)

attribute [local instance] charZero_res

/-- The residue field of the point of a witness is finite over `ℚ` (it embeds in the number field `K`). -/
theorem finite_res : Module.Finite ℚ ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) :=
  Module.Finite.of_injective (resEmb hp w).toRatAlgHom.toLinearMap (resEmb_injective hp w)

/-- **`[κ(x) : ℚ]` divides `d = [K : ℚ]`** for the point `x` of `Y₁(p)` of a witness. -/
theorem finrank_res_dvd : Module.finrank ℚ ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) ∣ d := by
  letI : Algebra ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) w.K := (resEmb hp w).toAlgebra
  haveI : IsScalarTower ℚ ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) w.K :=
    IsScalarTower.of_algebraMap_eq fun r => by
      simp only [RingHom.algebraMap_toAlgebra, eq_ratCast, map_ratCast]
  haveI := finite_res hp w
  refine ⟨Module.finrank ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) w.K, ?_⟩
  rw [Module.finrank_mul_finrank, w.finrank_eq]

/-- The residue degree of the point of a witness is positive. -/
theorem finrank_res_pos : 0 < Module.finrank ℚ ((UniversalTate.yOne.{0} p).residueField (modPt hp w)) := by
  haveI := finite_res hp w
  exact Module.finrank_pos

end Degree

/-! ## A concrete model of the closed points of `X₁(p)` over `ℚ` -/

/-- The closed points of `Y₁(p)_ℚ` in Tau Ceti's model: points of `Y₁(p)` whose residue field has characteristic
`0` and is finite over `ℚ` (closed points of the generic fibre). -/
structure Y1Cl (p : ℕ) where
  /-- the point of Tau Ceti's `Y₁(p)` -/
  x : UniversalTate.yOne.{0} p
  /-- its residue field has characteristic `0` -/
  charZero : CharZero ((UniversalTate.yOne.{0} p).residueField x)
  /-- and is finite over `ℚ` -/
  finite : letI := charZero; Module.Finite ℚ ((UniversalTate.yOne.{0} p).residueField x)

/-- The degree `[κ(x) : ℚ]` of a closed point of `Y₁(p)_ℚ`. -/
noncomputable def Y1Cl.deg {p : ℕ} (y : Y1Cl p) : ℕ :=
  letI := y.charZero; Module.finrank ℚ ((UniversalTate.yOne.{0} p).residueField y.x)

theorem Y1Cl.deg_pos {p : ℕ} (y : Y1Cl p) : 0 < y.deg := by
  letI := y.charZero
  haveI := y.finite
  exact Module.finrank_pos

/-- The closed point of `Y₁(p)_ℚ` of a witness (`p ≥ 4`). -/
noncomputable def witnessCl (hp : 4 ≤ p) (w : PointOfOrder d p) : Y1Cl p :=
  ⟨modPt hp w, charZero_res hp w, finite_res hp w⟩

theorem witnessCl_deg_dvd (hp : 4 ≤ p) (w : PointOfOrder d p) : (witnessCl hp w).deg ∣ d :=
  finrank_res_dvd hp w

/-- The closed points of the concrete model of `X₁(p)` over `ℚ`: for `p ≥ 4` the closed points of Tau Ceti's
`Y₁(p)_ℚ`; for `p < 4` (outside the paper's range, where the Tate normal form does not apply) one point standing for
the moduli point of a witness; and the cusps, which are abstract data (Tau Ceti's `Y₁(p)` is the open curve). -/
inductive TCl (Cusp : ℕ → Type) : ℕ → Type
  | pt {p : ℕ} (hp : 4 ≤ p) (y : Y1Cl p) : TCl Cusp p
  | small {p : ℕ} (hp : p < 4) : TCl Cusp p
  | cusp {p : ℕ} (c : Cusp p) : TCl Cusp p

/-- The data of the concrete model that Tau Ceti does not provide: the cusps of `X₁(p)` with their degrees, and
the diamond operators. -/
structure CuspData : Type 1 where
  /-- the cusps of `X₁(p)` (closed points over `ℚ`) -/
  Cusp : ℕ → Type
  /-- their degrees -/
  cdeg : {p : ℕ} → Cusp p → ℕ
  /-- the diamond operators on the closed points of `Y₁(p)_ℚ` -/
  diaY : {p : ℕ} → ℕ → Y1Cl p → Y1Cl p
  /-- and on the cusps -/
  diaC : {p : ℕ} → ℕ → Cusp p → Cusp p

/-- **The concrete model of the closed points of `X₁(p)` over `ℚ`**: non-cuspidal closed points are the closed
points of Tau Ceti's `Y₁(p)_ℚ` with their residue degrees, and the point of a witness is its moduli point. -/
noncomputable def tcModel (D : CuspData) : Paper57.Stage2.X1Model where
  Cl := TCl D.Cusp
  deg := fun x => match x with
    | .pt _ y => y.deg
    | .small _ => 1
    | .cusp c => D.cdeg c
  IsCusp := fun x => match x with
    | .cusp _ => True
    | _ => False
  dia := fun a x => match x with
    | .pt h y => .pt h (D.diaY a y)
    | .small h => .small h
    | .cusp c => .cusp (D.diaC a c)
  pt := fun {d p} w => if h : 4 ≤ p then .pt h (witnessCl h w) else .small (by omega)

/-- **The witness link holds for the concrete model** (for any cusp data with positive cusp degrees): closed points
have positive degree, the point of a witness is not a cusp, and its degree divides `d`. This is Stage 2's (M) input
`X1Link` proved for the actual moduli point on Tau Ceti's `Y₁(p)`. -/
theorem tcModel_link (D : CuspData) (hc : ∀ {p : ℕ} (c : D.Cusp p), 0 < D.cdeg c) :
    Paper57.Stage2.X1Link (tcModel D) where
  deg_pos := fun x => by
    cases x with
    | pt h y => exact y.deg_pos
    | small h => exact Nat.one_pos
    | cusp c => exact hc c
  pt_not_cusp := fun {d p} w => by
    by_cases h : 4 ≤ p
    · have e : (tcModel D).pt w = TCl.pt h (witnessCl h w) := dif_pos h
      rw [e]; simp [tcModel]
    · have e : (tcModel D).pt w = TCl.small (by omega) := dif_neg h
      rw [e]; simp [tcModel]
  pt_deg_dvd := fun {d p} w => by
    by_cases h : 4 ≤ p
    · have e : (tcModel D).pt w = TCl.pt h (witnessCl h w) := dif_pos h
      rw [e]; exact witnessCl_deg_dvd h w
    · have e : (tcModel D).pt w = TCl.small (by omega) := dif_neg h
      rw [e]; exact one_dvd d

end Paper57.Stage4.Geom
