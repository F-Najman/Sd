import Paper57.Stage4.Geom.GeomPoints
import Paper57.Stage4.Geom.TateDiamond

/-!
# Paper 57, Stage 4: the diamond operators on the closed and geometric points of Tau Ceti's `Y₁(p)`

For a closed point `y` of `Y₁(p)_ℚ` (`Geom.Y1Cl`), its canonical `κ(y)`-point
`Spec κ(y) ⟶ Y₁(p)` is a Tate normal form over `κ(y)`; `⟨a⟩` of it (`tdia`) is another `κ(y)`-point, hence a point
`⟨a⟩y` with an embedding `κ(⟨a⟩y) → κ(y)` (`gstep`). On geometric points `(y, ι : κ(y) → ℚ̄)` the diamond is
`(⟨a⟩y, ι ∘ j)`. Proved: on the `ℚ̄`-points of `Y₁(p)` this is `tdia` (`yOne_gmor_gstep`), so `⟨ab⟩ = ⟨a⟩⟨b⟩` and
`⟨±1⟩ = id` on geometric points, and the closed point below `⟨a⟩(y, ι)` is `⟨a⟩y` by construction.
-/

namespace Paper57.Stage4.Geom

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

attribute [local instance] Classical.propDecidable

variable {p : ℕ}

instance Y1Cl.charZeroInst (y : Y1Cl p) : CharZero y.res := y.charZero

/-- The canonical `κ(y)`-point of a closed point `y` of `Y₁(p)_ℚ`. -/
noncomputable def xi (y : Y1Cl p) : Spec (CommRingCat.of y.res) ⟶ UniversalTate.yOne.{0} p :=
  (UniversalTate.yOne.{0} p).fromSpecResidueField y.x

section OfPoint

variable {K : Type} [Field K] [CharZero K] [Module.Finite ℚ K]

/-- The closed point of `Y₁(p)_ℚ` under a `K`-point, `K` a number field. -/
noncomputable def clOf (f : Spec (CommRingCat.of K) ⟶ UniversalTate.yOne.{0} p) : Y1Cl p where
  x := (Scheme.SpecToEquivOfField K _ f).1
  charZero := (RingHom.charZero_iff (Scheme.SpecToEquivOfField K _ f).2.hom.injective).mpr inferInstance
  finite := by
    letI := (RingHom.charZero_iff (Scheme.SpecToEquivOfField K _ f).2.hom.injective).mpr (inferInstance : CharZero K)
    exact Module.Finite.of_injective (Scheme.SpecToEquivOfField K _ f).2.hom.toRatAlgHom.toLinearMap
      (Scheme.SpecToEquivOfField K _ f).2.hom.injective

/-- The embedding of its residue field into `K`. -/
noncomputable def embOf (f : Spec (CommRingCat.of K) ⟶ UniversalTate.yOne.{0} p) : (clOf f).res →+* K :=
  (Scheme.SpecToEquivOfField K _ f).2.hom

theorem clOf_spec (f : Spec (CommRingCat.of K) ⟶ UniversalTate.yOne.{0} p) :
    (Scheme.SpecToEquivOfField K _).symm ⟨(clOf f).x, CommRingCat.ofHom (embOf f)⟩ = f := by
  exact (Scheme.SpecToEquivOfField K _).symm_apply_apply f

end OfPoint

/-- The `F`-points of `Y₁(p)` are natural in the field: composing with `Spec φ` maps the Tate normal form by `φ`. -/
theorem yOnePointsEquiv_comp {K L : Type} [Field K] [Field L] [NeZero p] (φ : K →+* L)
    (f : Spec (CommRingCat.of K) ⟶ UniversalTate.yOne.{0} p) :
    (UniversalTate.yOnePointsEquiv L p (Spec.map (CommRingCat.ofHom φ) ≫ f)).1 =
      Prod.map φ φ (UniversalTate.yOnePointsEquiv K p f).1 := by
  rw [UniversalTate.coe_yOnePointsEquiv_apply, UniversalTate.coe_yOnePointsEquiv_apply, Category.assoc]
  conv_lhs => rw [← Spec.map_preimage (f ≫ UniversalTate.yOneι p), ← Spec.map_comp, Spec.preimage_map]
  rfl

/-- One diamond step on a closed point: `⟨a⟩y` with the embedding `κ(⟨a⟩y) → κ(y)` (the identity outside
`DiaOK p a`). -/
noncomputable def gstep (a : ℕ) (y : Y1Cl p) : Σ y' : Y1Cl p, (y'.res →+* y.res) :=
  if h : DiaOK p a then
    haveI : NeZero p := ⟨by have := h.1; omega⟩
    ⟨clOf ((UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y)))),
      embOf ((UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y))))⟩
  else ⟨y, RingHom.id _⟩

/-- **The diamond operator `⟨a⟩` on the closed points of Tau Ceti's `Y₁(p)_ℚ`.** -/
noncomputable def diaYc (a : ℕ) (y : Y1Cl p) : Y1Cl p := (gstep a y).1

/-- The `ℚ̄`-point of `Y₁(p)` of a geometric point `(y, ι)`. -/
noncomputable def gmor (y : Y1Cl p) (ι : y.geom) : Spec (CommRingCat.of Qbar) ⟶ UniversalTate.yOne.{0} p :=
  (Scheme.SpecToEquivOfField Qbar _).symm ⟨y.x, CommRingCat.ofHom ι.toRingHom⟩

theorem gmor_eq (y : Y1Cl p) (ι : y.geom) : gmor y ι = Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ xi y := rfl

/-- The diamond step on geometric points. -/
noncomputable def gdiaPt (a : ℕ) (y : Y1Cl p) (ι : y.geom) : (gstep a y).1.geom :=
  ι.comp (gstep a y).2.toRatAlgHom

/-- The `ℚ̄`-point of `(y', ι ∘ j)` is `Spec ι` followed by the `κ(y)`-point of `(y', j)`. -/
theorem gmor_comp (y y' : Y1Cl p) (j : y'.res →+* y.res) (ι : y.geom) :
    gmor y' (ι.comp j.toRatAlgHom) = Spec.map (CommRingCat.ofHom ι.toRingHom) ≫
      (Scheme.SpecToEquivOfField y.res _).symm ⟨y'.x, CommRingCat.ofHom j⟩ := by
  show Spec.map _ ≫ _ = Spec.map _ ≫ (Spec.map _ ≫ _)
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem gstep_spec [NeZero p] {a : ℕ} (h : DiaOK p a) (y : Y1Cl p) :
    (Scheme.SpecToEquivOfField y.res _).symm ⟨(gstep a y).1.x, CommRingCat.ofHom (gstep a y).2⟩ =
      (UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y))) := by
  have key : ∀ s : Σ y' : Y1Cl p, (y'.res →+* y.res),
      s = ⟨clOf ((UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y)))),
        embOf ((UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y))))⟩ →
      (Scheme.SpecToEquivOfField y.res _).symm ⟨s.1.x, CommRingCat.ofHom s.2⟩ =
        (UniversalTate.yOnePointsEquiv y.res p).symm (tdia a (UniversalTate.yOnePointsEquiv y.res p (xi y))) := by
    rintro s rfl
    exact clOf_spec _
  exact key (gstep a y) (by rw [gstep, dif_pos h])

/-- **On `ℚ̄`-points of `Y₁(p)`, the geometric diamond step is `tdia`.** -/
theorem yOne_gmor_gstep [NeZero p] {a : ℕ} (h : DiaOK p a) (y : Y1Cl p) (ι : y.geom) :
    UniversalTate.yOnePointsEquiv Qbar p (gmor (gstep a y).1 (gdiaPt a y ι)) =
      tdia a (UniversalTate.yOnePointsEquiv Qbar p (gmor y ι)) := by
  apply Subtype.ext
  rw [gdiaPt, gmor_comp, gstep_spec h, yOnePointsEquiv_comp, Equiv.apply_symm_apply, gmor_eq]
  exact (tdia_map ι.toRingHom _ _ (yOnePointsEquiv_comp ι.toRingHom (xi y))).symm

/-- A geometric point is determined by its `ℚ̄`-point of `Y₁(p)`. -/
theorem gmor_inj {y y' : Y1Cl p} {ι : y.geom} {ι' : y'.geom} (h : gmor y ι = gmor y' ι') :
    ∃ e : y = y', e ▸ ι = ι' := by
  have h2 := (Scheme.SpecToEquivOfField Qbar _).symm.injective h
  obtain ⟨x, c, f⟩ := y
  obtain ⟨x', c', f'⟩ := y'
  obtain ⟨hx, h3⟩ := Sigma.mk.inj_iff.mp h2
  subst hx
  refine ⟨rfl, ?_⟩
  have h4 := eq_of_heq h3
  ext t
  exact congrArg (fun g => g.hom t) h4

/-! ## The concrete diamond operators in the model -/

/-- The cusp data without the diamond operators on non-cuspidal points (which are now concrete). -/
structure CuspData2 : Type 1 where
  /-- the cusps of `X₁(p)` (closed points over `ℚ`) -/
  Cusp : ℕ → Type
  /-- their degrees -/
  cdeg : {p : ℕ} → Cusp p → ℕ
  /-- the diamond operators on the cusps (the actual `⟨a⟩` for `p` prime `≥ 5`, `p ∤ a`; by convention the identity
  for `p ∣ a`, as the unguarded `Sieve.RedLink.red_dia` requires, see `Geom.redLink_tcModel_of`) -/
  diaC : {p : ℕ} → ℕ → Cusp p → Cusp p

/-- The cusp data with the concrete diamond operators `diaYc` on the closed points of Tau Ceti's `Y₁(p)_ℚ`. -/
noncomputable def CuspData2.toCuspData (D : CuspData2) : CuspData where
  Cusp := D.Cusp
  cdeg := D.cdeg
  diaY := fun a y => diaYc a y
  diaC := D.diaC

variable {D : CuspData2} {GC : GeomCuspData D.toCuspData}

/-- The data of `X1Geom` that remain abstract: the diamond operators on the geometric cusps, the orders of the
automorphism groups of CM curves, and the CM predicate. -/
structure GeomExtra2 (GC : GeomCuspData D.toCuspData) : Type 1 where
  /-- the diamond operators on geometric cusps -/
  gcdia : {p : ℕ} → ℕ → GC.GCusp p → GC.GCusp p
  /-- `#𝒪^×` for a CM curve -/
  autOrd : {p : ℕ} → TGPt GC p → ℕ
  /-- the CM predicate of `X1Geom.CMIn` -/
  CMIn : {p : ℕ} → TGPt GC p → Prop

/-- The diamond operator on the concrete geometric points: concrete on the `ℚ̄`-points of `Y₁(p)`. -/
noncomputable def gdiaT (GE : GeomExtra2 GC) {p : ℕ} (a : ℕ) : TGPt GC p → TGPt GC p
  | .pt hp y ι => .pt hp (gstep a y).1 (gdiaPt a y ι)
  | .small hp => .small hp
  | .cusp g => .cusp (GE.gcdia a g)

/-- `GeomExtra` with the concrete diamond operators. -/
noncomputable def GeomExtra2.toGeomExtra (GE : GeomExtra2 GC) : GeomExtra GC where
  gdia := fun a z => gdiaT GE a z
  autOrd := GE.autOrd
  CMIn := GE.CMIn

/-- (M) The facts about the diamond operators on the cusps (the cusps are data). -/
structure CuspDiaLink (GE : GeomExtra2 GC) : Prop where
  /-- `⟨a⟩` on geometric cusps lies over `⟨a⟩` on closed cusps -/
  ccl_gdia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (g : GC.GCusp p), ¬ p ∣ a →
    GC.ccl (GE.gcdia a g) = D.diaC a (GC.ccl g)
  /-- `⟨ab⟩ = ⟨a⟩⟨b⟩` on geometric cusps -/
  gcdia_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (g : GC.GCusp p), ¬ p ∣ a → ¬ p ∣ b →
    GE.gcdia (a * b) g = GE.gcdia a (GE.gcdia b g)
  /-- `⟨±1⟩` is the identity on geometric cusps -/
  gcdia_pm1 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (g : GC.GCusp p),
    (a % p = 1 ∨ a % p = p - 1) → GE.gcdia a g = g

theorem diaOK_of {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) : DiaOK p a := ⟨by omega, hp, ha⟩

theorem gstep_pt_eq {p : ℕ} [NeZero p] (hp : 4 ≤ p) {y y' : Y1Cl p} {ι : y.geom} {ι' : y'.geom}
    (h : UniversalTate.yOnePointsEquiv Qbar p (gmor y ι) = UniversalTate.yOnePointsEquiv Qbar p (gmor y' ι')) :
    (TGPt.pt hp y ι : TGPt GC p) = TGPt.pt hp y' ι' := by
  obtain ⟨e, he⟩ := gmor_inj ((UniversalTate.yOnePointsEquiv Qbar p).injective h)
  subst e
  subst he
  rfl

/-- **The diamond facts of `X1GeomLinkBF` hold for the concrete geometric points** (`cl_gdia`, `gdia_mul`,
`gdia_pm1`): on the `ℚ̄`-points of Tau Ceti's `Y₁(p)` they are proved (`yOne_gmor_gstep`, `tdia_mul`,
`tdia_of_mod_one`, `tdia_of_mod_neg`); on the cusps they are the (M) data of `CuspDiaLink`. -/
theorem tcGeom_cl_gdia (GE : GeomExtra2 GC) (L : CuspDiaLink GE) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a : ℕ)
    (z : TGPt GC p) (ha : ¬ p ∣ a) :
    (tcGeom GC GE.toGeomExtra).cl ((tcGeom GC GE.toGeomExtra).gdia a z) =
      (tcModel D.toCuspData).dia a ((tcGeom GC GE.toGeomExtra).cl z) := by
  cases z with
  | pt hq y ι => rfl
  | small hq => rfl
  | cusp g =>
    exact congrArg TCl.cusp (L.ccl_gdia hp h5 a g ha)

theorem tcGeom_gdia_mul (GE : GeomExtra2 GC) (L : CuspDiaLink GE) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (a b : ℕ) (z : TGPt GC p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    (tcGeom GC GE.toGeomExtra).gdia (a * b) z =
      (tcGeom GC GE.toGeomExtra).gdia a ((tcGeom GC GE.toGeomExtra).gdia b z) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hab : ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim ha hb
  cases z with
  | pt hq y ι =>
    show TGPt.pt hq (gstep (a * b) y).1 (gdiaPt (a * b) y ι) =
      TGPt.pt hq (gstep a (gstep b y).1).1 (gdiaPt a (gstep b y).1 (gdiaPt b y ι))
    apply gstep_pt_eq hq
    rw [yOne_gmor_gstep (diaOK_of hp h5 hab), yOne_gmor_gstep (diaOK_of hp h5 ha),
      yOne_gmor_gstep (diaOK_of hp h5 hb), tdia_mul (diaOK_of hp h5 ha) (diaOK_of hp h5 hb)]
  | small hq => rfl
  | cusp g =>
    show TGPt.cusp (GE.gcdia (a * b) g) = TGPt.cusp (GE.gcdia a (GE.gcdia b g))
    rw [L.gcdia_mul hp h5 a b g ha hb]

theorem tcGeom_gdia_pm1 (GE : GeomExtra2 GC) (L : CuspDiaLink GE) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (a : ℕ) (z : TGPt GC p) (h : a % p = 1 ∨ a % p = p - 1) :
    (tcGeom GC GE.toGeomExtra).gdia a z = z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ha : ¬ p ∣ a := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  cases z with
  | pt hq y ι =>
    show TGPt.pt hq (gstep a y).1 (gdiaPt a y ι) = TGPt.pt hq y ι
    apply gstep_pt_eq hq
    rw [yOne_gmor_gstep (diaOK_of hp h5 ha)]
    rcases h with h | h
    · exact tdia_of_mod_one hq h _
    · exact tdia_of_mod_neg hq h _
  | small hq => rfl
  | cusp g =>
    show TGPt.cusp (GE.gcdia a g) = TGPt.cusp g
    rw [L.gcdia_pm1 hp h5 a g h]

end Paper57.Stage4.Geom
