import Paper57.Stage3.Leaves.Bundles
import Paper57.Stage3.Narrow.Sanity

/-!
# Paper 57, Stage 3, track F: toy instances of the new input structures

Satisfiability checks (as track D's `Narrow/Sanity.lean`): each new structure of track F has an
inhabitant, so its fields are not contradictory in isolation.

* `toyFrob2Cusp : Frob2CuspInputs cG cD` (genuine in the relevant respect: one non-rational cusp with
  two geometric points, swapped by `σ₂ = ⟨2⟩` and by `Φ`, so `red_surj` and `cusp_gal` are not vacuous);
* `toyY73Cusp : Y73CuspInputs yD` (likewise: `σ₃ = ⟨3⟩`, `Φ = s` swap the two geometric points);
* `toyFin : Y73FiniteLink yD yP` (degenerate: `Pic = ℤ`, `π_* = 9`, `π^* = 1`);
* `toyCMFix : CMFixLink mQ2 () toyWeil` (with track D's toy Weil data);
* `toyCMField : CMFieldInputs mCM` (degenerate: `Aut(E)` trivial, `F = ℚ̄`).

The toy geometric data `cG`, `yG` (and `mG`) do not satisfy `X1GeomLink`, so these inhabitants are genuine
only in isolation (Stage 3 review of track F, S4). A joint toy for `lem:frob2`, satisfying `X1GeomLink` and
`Frob2CuspInputs` at once with a non-rational cusp moved by `σ₂`, `⟨2⟩` and `Φ` at `p = 5`, is in
`Leaves/Joint.lean` (by the reviewer). No joint toy exists for `Y73CuspInputs` with `X1QuotLink` or for
`CMFixLink`.
-/

namespace Paper57.Stage3.Leaves.Sanity

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage3.Lemmas
  Paper57.Stage3.Leaves Paper57.Stage3.Lemmas.Y89 Paper57.Stage3.Narrow.WeilY89

/-! ## `Frob2CuspInputs` -/

/-- one closed point of `X₁(p)`, a cusp of degree `2` -/
abbrev cX : X1Model where
  Cl _ := Unit
  deg _ := 2
  IsCusp _ := True
  dia _ x := x
  pt _ := ()

/-- its two geometric points, swapped by Galois and by `⟨2⟩` -/
abbrev cG : X1Geom cX where
  Γ := Unit
  Pt _ := Bool
  cl _ := ()
  gal _ y := !y
  gdia a y := if a = 2 then !y else y
  autOrd _ := 2
  CMIn _ := False

/-- `X₁(p)_{𝔽₂}`: one closed point, a non-rational cusp of degree `2` -/
abbrev cF : F2Model where
  Pt _ := Unit
  kind _ := FKind.nonRatCusp
  deg _ := 2
  dia _ x := x

/-- its two geometric points, swapped by `Φ` and by `⟨2⟩` -/
abbrev cD : Frob2.Frob2Data cF where
  Geo _ := Bool
  cl _ := ()
  frob g := !g
  gdia a g := if a = 2 then !g else g

/-- **`Frob2CuspInputs` is satisfiable**, with a non-rational cusp. -/
def toyFrob2Cusp : CuspFrob.Frob2CuspInputs cG cD where
  sigma2 := ()
  red x := x
  cusp_gal _ _ := Or.inl fun _ _ => by simp
  red_surj _ _ g _ := ⟨g, ⟨trivial, Nat.one_lt_two⟩, rfl⟩
  red_dia _ _ _ _ := by simp
  red_frob _ _ _ _ := rfl

/-! ## `Y73CuspInputs` and `Y73FiniteLink` -/

/-- one closed point of `X₁(73)`, a cusp of degree `2` -/
abbrev yX : X1Model := cX

/-- two geometric points, swapped by Galois and by `⟨3⟩` -/
abbrev yG : X1Geom yX where
  Γ := Unit
  Pt _ := Bool
  cl _ := ()
  gal _ y := !y
  gdia a y := if a = 3 then !y else y
  autOrd _ := 2
  CMIn _ := False

/-- one closed point with two geometric points, swapped by Galois -/
abbrev yCurve : GCurve Unit := ⟨Unit, fun _ => 2, fun _ => True, Bool, fun _ => (), fun _ y => !y⟩

/-- `X₀(73)`, `Y`, and the maps -/
abbrev yQ2 : X1Quot yG where
  X0 _ := yCurve
  pi0 _ := ⟨fun _ => (), fun y => y⟩
  XH _ := yCurve
  piH _ _ := ()
  piHg _ x := x
  gH _ := 2
  rhoH _ := ⟨fun _ => (), fun y => y⟩

/-- toy data for `Y`: `s` and `Φ` swap the two geometric points of the cusp of `Y_{𝔽₃}` -/
abbrev yD : Y73.Y73Data yQ2 where
  s y := y
  sg y := !y
  Pic := ℤ
  cls _ := 1
  pdeg := AddMonoidHom.id ℤ
  sP := AddMonoidHom.id ℤ
  gon := 5
  Pt3 := Unit
  deg3 _ := 2
  kind3 _ := FKind.nonRatCusp
  s3 b := b
  red3 _ := {()}
  Pic3 := ℤ
  cls3 _ := 1
  redP := AddMonoidHom.id ℤ
  Geo3 := Bool
  cl3 _ := ()
  frob g := !g
  sg3 g := !g
  fd _ := Narrow.Sanity.toyFrobPt
  Fn := Unit
  ord _ _ := 0
  pole _ := 0
  fdeg _ := 0
  IsConst _ := True

/-- **`Y73CuspInputs` is satisfiable**, with a non-rational cusp. -/
def toyY73Cusp : CuspFrob.Y73CuspInputs yD where
  sigma3 := ()
  redY y := y
  cusp_gal := Or.inl fun _ _ => by simp
  red_surj g _ := ⟨g, ⟨trivial, Nat.one_lt_two⟩, rfl⟩
  red_frob _ := rfl
  red_s _ := rfl

/-- `Pic(X₁(p)) = ℤ` -/
abbrev yP : X1Pic yX where
  Pic _ := ℤ
  cls _ := 1
  pdeg _ := AddMonoidHom.id ℤ
  T2 x := {x, x, x}
  T2P _ := AddMonoidHom.id ℤ
  diaP _ _ := AddMonoidHom.id ℤ
  c0 _ := ()

/-- **`Y73FiniteLink` is satisfiable** (degenerate). -/
def toyFin : FiniteY73.Y73FiniteLink yD yP where
  pb := AddMonoidHom.id ℤ
  pf := 9 • AddMonoidHom.id ℤ
  pf_pb _ := rfl
  pb_J _ h := h
  pf_dia _ := rfl
  tors9 := (Set.finite_singleton (0 : ℤ)).subset fun _ ht => ht.1

/-! ## `CMFixLink` and `CMFieldInputs` -/

/-- one non-cuspidal geometric point -/
abbrev mG : X1Geom Narrow.Sanity.toyX where
  Γ := Unit
  Pt _ := Unit
  cl _ := false
  gal _ y := y
  gdia _ y := y
  autOrd _ := 2
  CMIn _ := False

/-- `Y` with one closed point of degree `2` -/
abbrev mCurve : GCurve Unit := ⟨Unit, fun _ => 2, fun _ => False, Unit, fun _ => (), fun _ y => y⟩

/-- the quotients -/
abbrev mQ2 : X1Quot mG where
  X0 _ := mCurve
  pi0 _ := ⟨fun _ => (), fun _ => ()⟩
  XH _ := mCurve
  piH _ _ := ()
  piHg _ _ := ()
  gH _ := 2
  rhoH _ := ⟨fun _ => (), fun _ => ()⟩

/-- **`CMFixLink` is satisfiable** (with track D's toy Weil data). -/
noncomputable def toyCMFix : CMFix.CMFixLink mQ2 () toyWeil where
  x := ()
  nc := id
  img := rfl
  aut_dia _ _ _ _ _ := rfl

/-- trivial `Aut(E)` -/
abbrev mCM : FixedCM.CMData mG where
  Aut _ := Unit
  EP _ := ℤ
  pt _ := 1
  act _ _ := AddMonoidHom.id ℤ
  neg1 _ := 1
  GalF _ := Unit
  galA _ _ α := α
  galP _ _ := AddMonoidHom.id ℤ

/-- **`CMFieldInputs` is satisfiable** (degenerate). -/
noncomputable def toyCMField : CMField.CMFieldInputs mCM where
  C := ⟨fun _ => ⊤, fun _ _ => AlgEquiv.refl, fun _ _ => 1⟩
  gq_surj _ _ τ hτ := ⟨(), by
    ext a
    exact ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ a trivial).symm⟩
  aw_gal _ _ _ _ := by simp
  cmIn_of _ _ α h1 _ _ := absurd (Subsingleton.elim α 1) h1

end Paper57.Stage3.Leaves.Sanity
