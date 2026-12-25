import Paper57.Stage4.Geom.ModuliPoint
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Paper57.Stage2.Global.Geom

/-!
# Paper 57, Stage 4: the geometric points of Tau Ceti's `Y₁(p)` over `ℚ̄`

For a closed point `y` of `Y₁(p)_ℚ` (`Geom.Y1Cl`: a point of Tau Ceti's `Y₁(p)` with residue
field `κ(y)` of characteristic `0`, finite over `ℚ`), its geometric points are the `ℚ`-embeddings `κ(y) → ℚ̄`
(mathlib's `Scheme.SpecToEquivOfField`: a `ℚ̄`-point of `Y₁(p)` is a point with an embedding of its residue field), and
`Gal(ℚ̄/ℚ)` acts by composition. Proved here: a closed point of degree `n` has exactly `n` geometric points, and the
Galois group acts transitively on them.
-/

namespace Paper57.Stage4.Geom

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

/-- `ℚ̄`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- `Gal(ℚ̄/ℚ)`. -/
abbrev GalQ : Type := Qbar ≃ₐ[ℚ] Qbar

/-- The residue field of a closed point of `Y₁(p)_ℚ`. -/
abbrev Y1Cl.res {p : ℕ} (y : Y1Cl p) : Type := (UniversalTate.yOne.{0} p).residueField y.x

/-- The `ℚ`-algebra structure on the residue field (characteristic `0`). -/
noncomputable instance Y1Cl.ratAlgebra {p : ℕ} (y : Y1Cl p) : Algebra ℚ y.res :=
  letI := y.charZero; DivisionRing.toRatAlgebra

instance Y1Cl.finiteRes {p : ℕ} (y : Y1Cl p) : Module.Finite ℚ y.res := by
  letI := y.charZero; exact y.finite

/-- The geometric points over a closed point `y`: the `ℚ`-embeddings `κ(y) → ℚ̄`. -/
abbrev Y1Cl.geom {p : ℕ} (y : Y1Cl p) : Type := y.res →ₐ[ℚ] Qbar

/-- The degree of `y` is `[κ(y) : ℚ]` (with the canonical `ℚ`-algebra structure). -/
theorem Y1Cl.deg_eq {p : ℕ} (y : Y1Cl p) : y.deg = Module.finrank ℚ y.res := by
  unfold Y1Cl.deg; rfl

/-- **A closed point of degree `n` has exactly `n` geometric points**: the number of `ℚ`-embeddings of `κ(y)` into
`ℚ̄` is `[κ(y) : ℚ]` (characteristic `0`, so separable). -/
theorem Y1Cl.card_geom {p : ℕ} (y : Y1Cl p) : Nat.card y.geom = y.deg := by
  rw [Y1Cl.deg_eq, ← Field.finSepDegree_eq_of_isAlgClosed ℚ y.res Qbar,
    Field.finSepDegree_eq_finrank_of_isSeparable]

/-- **`Gal(ℚ̄/ℚ)` acts transitively on the geometric points of a closed point.** -/
theorem Y1Cl.exists_gal {p : ℕ} (y : Y1Cl p) (ι ι' : y.geom) : ∃ σ : GalQ, σ.toAlgHom.comp ι = ι' := by
  letI : Algebra y.res Qbar := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ y.res Qbar := IsScalarTower.of_algebraMap_eq fun r => by
    simp only [RingHom.algebraMap_toAlgebra, map_ratCast, eq_ratCast]
  haveI : Algebra.IsAlgebraic y.res Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) y.res
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := y.res) (M := Qbar)
    (E := Qbar) ι'
  have hbij : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hbij, ?_⟩
  ext a
  have := congrArg (fun f : y.res →ₐ[ℚ] Qbar => f a) hφ
  simpa [AlgHom.domRestrict, RingHom.algebraMap_toAlgebra] using this

/-! ## The concrete geometric points of `X₁(p)` -/

/-- The geometric cusps of `X₁(p)` (data Tau Ceti does not provide, as its `Y₁(p)` is the open curve), with the closed
cusp below each and the Galois action, and the (M) facts that the closed cusps are the Galois orbits. -/
structure GeomCuspData (D : CuspData) : Type 1 where
  /-- the geometric cusps -/
  GCusp : ℕ → Type
  /-- the closed cusp below a geometric cusp -/
  ccl : {p : ℕ} → GCusp p → D.Cusp p
  /-- the Galois action -/
  cgal : {p : ℕ} → GalQ → GCusp p → GCusp p
  /-- (M) a closed cusp of degree `n` has exactly `n` geometric cusps -/
  ncard : ∀ {p : ℕ} (c : D.Cusp p), {g : GCusp p | ccl g = c}.ncard = D.cdeg c
  /-- (M) Galois preserves the closed cusp below a geometric cusp -/
  ccl_gal : ∀ {p : ℕ} (σ : GalQ) (g : GCusp p), ccl (cgal σ g) = ccl g
  /-- (M) Galois acts transitively on the geometric cusps of a closed cusp -/
  trans : ∀ {p : ℕ} (g g' : GCusp p), ccl g = ccl g' → ∃ σ, cgal σ g = g'

/-- The geometric points of the concrete model of `X₁(p)`: for `p ≥ 4` the pairs `(y, ι)` of a closed point `y` of
Tau Ceti's `Y₁(p)_ℚ` and an embedding `ι : κ(y) → ℚ̄` (the `ℚ̄`-points of `Y₁(p)`); for `p < 4` one point; and the
geometric cusps. -/
inductive TGPt {D : CuspData} (GC : GeomCuspData D) : ℕ → Type
  | pt {p : ℕ} (hp : 4 ≤ p) (y : Y1Cl p) (ι : y.geom) : TGPt GC p
  | small {p : ℕ} (hp : p < 4) : TGPt GC p
  | cusp {p : ℕ} (g : GC.GCusp p) : TGPt GC p

variable {D : CuspData} (GC : GeomCuspData D)

/-- The closed point below a geometric point. -/
def TGPt.cl {p : ℕ} : TGPt GC p → TCl D.Cusp p
  | .pt hp y _ => .pt hp y
  | .small hp => .small hp
  | .cusp g => .cusp (GC.ccl g)

/-- The Galois action on geometric points (composition with `σ` on the embedding). -/
noncomputable def TGPt.gal {p : ℕ} (σ : GalQ) : TGPt GC p → TGPt GC p
  | .pt hp y ι => .pt hp y (σ.toAlgHom.comp ι)
  | .small hp => .small hp
  | .cusp g => .cusp (GC.cgal σ g)

/-- The data of `X1Geom` that remain abstract on the concrete geometric points: the diamond operators, the orders of
the automorphism groups of CM curves, and the CM predicate. -/
structure GeomExtra (GC : GeomCuspData D) : Type 1 where
  /-- the diamond operator `⟨a⟩ : (E, P) ↦ (E, aP)` on geometric points -/
  gdia : {p : ℕ} → ℕ → TGPt GC p → TGPt GC p
  /-- `#𝒪^×` for a CM curve -/
  autOrd : {p : ℕ} → TGPt GC p → ℕ
  /-- the CM predicate of `X1Geom.CMIn` -/
  CMIn : {p : ℕ} → TGPt GC p → Prop

/-- **The concrete geometric points of `X₁(p)`** over the concrete closed points `tcModel D`. -/
noncomputable def tcGeom (GE : GeomExtra GC) : Paper57.Stage2.Global.X1Geom (tcModel D) where
  Γ := GalQ
  Pt := TGPt GC
  cl := fun y => TGPt.cl GC y
  gal := fun σ y => TGPt.gal GC σ y
  gdia := GE.gdia
  autOrd := GE.autOrd
  CMIn := GE.CMIn

theorem TGPt.cl_pt_iff {p : ℕ} (hp : 4 ≤ p) (y : Y1Cl p) (z : TGPt GC p) :
    TGPt.cl GC z = TCl.pt hp y ↔ ∃ ι, z = TGPt.pt hp y ι := by
  cases z with
  | pt hp' y' ι =>
    simp only [TGPt.cl, TCl.pt.injEq, TGPt.pt.injEq]
    constructor
    · intro h; subst h; exact ⟨ι, rfl, HEq.rfl⟩
    · rintro ⟨ι', h, -⟩; exact h
  | small hp' => simp [TGPt.cl]
  | cusp g => simp [TGPt.cl]

variable {GC}

theorem TGPt.pt_injective {p : ℕ} (hp : 4 ≤ p) (y : Y1Cl p) :
    Function.Injective (fun ι : y.geom => (TGPt.pt hp y ι : TGPt GC p)) := by
  intro ι ι' h
  simpa using h

theorem TGPt.cusp_injective {p : ℕ} : Function.Injective (fun g : GC.GCusp p => (TGPt.cusp g : TGPt GC p)) := by
  intro g g' h
  simpa using h

theorem TGPt.fibre_pt {p : ℕ} (hp : 4 ≤ p) (y : Y1Cl p) :
    {z : TGPt GC p | TGPt.cl GC z = TCl.pt hp y} = Set.range (fun ι : y.geom => (TGPt.pt hp y ι : TGPt GC p)) := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_range]
  rw [TGPt.cl_pt_iff]
  exact ⟨fun ⟨ι, h⟩ => ⟨ι, h.symm⟩, fun ⟨ι, h⟩ => ⟨ι, h.symm⟩⟩

theorem TGPt.fibre_small {p : ℕ} (hp : p < 4) :
    {z : TGPt GC p | TGPt.cl GC z = TCl.small hp} = {TGPt.small hp} := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  cases z with
  | pt hp' y' ι => simp only [TGPt.cl, reduceCtorEq]
  | small hp' => simp [TGPt.cl]
  | cusp g => simp only [TGPt.cl, reduceCtorEq]

theorem TGPt.fibre_cusp {p : ℕ} (c : D.Cusp p) :
    {z : TGPt GC p | TGPt.cl GC z = TCl.cusp c} =
      (fun g : GC.GCusp p => (TGPt.cusp g : TGPt GC p)) '' {g | GC.ccl g = c} := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image]
  cases z with
  | pt hp' y' ι => simp [TGPt.cl]
  | small hp' => simp [TGPt.cl]
  | cusp g => simp [TGPt.cl]

/-- **The closed points of the concrete `X₁(p)` are the Galois orbits of its geometric points** (`GCurve.Valid`, for
every `p`): for the closed points of Tau Ceti's `Y₁(p)_ℚ` this is `Y1Cl.card_geom` and `Y1Cl.exists_gal`; for the
cusps it is the (M) data of `GeomCuspData`. Stage 2's (M) field `X1GeomLink.curve_valid` holds for `tcGeom`. -/
theorem tcGeom_valid (hc : ∀ {p : ℕ} (c : D.Cusp p), 0 < D.cdeg c) (GE : GeomExtra GC) (p : ℕ) :
    ((tcGeom GC GE).curve p).Valid where
  deg_pos x := (tcModel_link D hc).deg_pos x
  ncard_fibre x := by
    cases x with
    | pt hp y =>
      show {z : TGPt GC p | TGPt.cl GC z = TCl.pt hp y}.ncard = y.deg
      rw [TGPt.fibre_pt, Set.ncard_range_of_injective (TGPt.pt_injective hp y)]
      exact y.card_geom
    | small hp =>
      show {z : TGPt GC p | TGPt.cl GC z = TCl.small hp}.ncard = 1
      rw [TGPt.fibre_small, Set.ncard_singleton]
    | cusp c =>
      show {z : TGPt GC p | TGPt.cl GC z = TCl.cusp c}.ncard = D.cdeg c
      rw [TGPt.fibre_cusp, Set.ncard_image_of_injective _ TGPt.cusp_injective]
      exact GC.ncard c
  cl_gal σ z := by
    show TGPt.cl GC (TGPt.gal GC σ z) = TGPt.cl GC z
    cases z with
    | pt hp y ι => rfl
    | small hp => rfl
    | cusp g => simp only [TGPt.cl, TGPt.gal, TCl.cusp.injEq]; exact GC.ccl_gal σ g
  trans z z' h := by
    change TGPt.cl GC z = TGPt.cl GC z' at h
    cases z with
    | pt hp y ι =>
      cases z' with
      | pt hp' y' ι' =>
        simp only [TGPt.cl, TCl.pt.injEq] at h
        subst h
        obtain ⟨σ, hσ⟩ := y.exists_gal ι ι'
        exact ⟨σ, by show TGPt.pt hp y (σ.toAlgHom.comp ι) = TGPt.pt hp' y ι'; rw [hσ]⟩
      | small hp' => simp [TGPt.cl] at h
      | cusp g => simp [TGPt.cl] at h
    | small hp =>
      cases z' with
      | pt hp' y' ι' => simp [TGPt.cl] at h
      | small hp' => exact ⟨AlgEquiv.refl, rfl⟩
      | cusp g => simp [TGPt.cl] at h
    | cusp g =>
      cases z' with
      | pt hp' y' ι' => simp [TGPt.cl] at h
      | small hp' => simp [TGPt.cl] at h
      | cusp g' =>
        simp only [TGPt.cl, TCl.cusp.injEq] at h
        obtain ⟨σ, hσ⟩ := GC.trans g g' h
        exact ⟨σ, by show TGPt.cusp (GC.cgal σ g) = TGPt.cusp g'; rw [hσ]⟩

end Paper57.Stage4.Geom
