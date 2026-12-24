import Paper57.Stage2.Rel.Core
import Paper57.Stage2.FI.Core
import Paper57.Stage2.Bound.CorBound
import Paper57.Stage3.Lemmas.LemY
import Paper57.Stage3.Lemmas.Frob2
import Paper57.Stage3.Lemmas.FIMono
import Paper57.Stage3.Lemmas.FixedCM
import Paper57.Stage3.Lemmas.SubcoverMod
import Paper57.Stage3.Lemmas.Closed
import Paper57.Stage3.Lemmas.Dyadic
import Paper57.Stage3.Lemmas.Onecusp

/-!
# Paper 57, Stage 3, track B: the Stage 2 structures rebuilt with track B's theorems

Each definition below rebuilds a Stage 2 structure with one (O) field replaced by the corresponding
track B theorem; that these definitions typecheck shows that each theorem proves exactly the Stage 2
field it replaces (same statement, same models). Nothing here is an input.

| Stage 2 field (category) | track B theorem | narrower inputs |
|---|---|---|
| `Rel.RelInputs.lemY : LemY Q2` (O) | `lemY_of` | `LemYInputs Q2` (`Y73Inputs`, `Y89GInputs`) |
| `Stab.StabInputs.frob2` (O) | `Frob2.frob2_of` | `Frob2Inputs F` |
| `Global.X1GeomLink.fixed_cm` (O) | `FixedCM.fixed_cm_of` | `CMInputs G` (in `X1GeomLinkB`) |
| `Global.XH2Link.frob` in `SubcoverInputs.xh2` (O/M) | `SubcoverMod.XH2LinkB.toLink` | `XH2LinkB` (`FrobPt.Valid`) |
| `Global.GlobalCoreBase.closed` (O) | `Closed.closed_of` | `ClosedInputs X P gon` |
| `FI.FIMono FD` (O) | `FIMonoB.fiMono_of` | `FIMonoInputs FD` |
| `Bound.CorBoundInputs.dyadic` (O) | `Onecusp.dyadic_ofB` (`Dyadic.dyadic_of`) | `DyadicInputsB WindIndep` (`OnecuspInputs`, `DyadicRest`) |
-/

namespace Paper57.Stage3.Lemmas.Integration

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage2.Stab
  Paper57.Stage2.Rel Paper57.Stage2.FI Paper57.Stage2.Bound

/-- `RelInputs` with the (O) field `lemY` replaced by `LemYInputs`. -/
def relInputsOfB {X : X1Model} {F : F2Model} {R : RedModel X F} {S : StabInputs X F R}
    (RD : RelData S.Q F) (link : RelLink RD) (relD : RelD RD R S.RC)
    (orb53 : Bool → Multiset (F.Pt 53)) (rec53 : Rec53 RD orb53) (rec61 : Rec61 RD)
    (Q2 : X1Quot S.G) (quot2 : X1QuotLink Q2) (gH2 : ∀ p, Q2.gH p = 2) (lemYIn : LemYInputs Q2) :
    RelInputs X F R S :=
  ⟨RD, link, relD, orb53, rec53, rec61, Q2, quot2, gH2, lemY_of S.geom quot2 gH2 lemYIn⟩

/-- `StabInputs.ofBase` with `frob2` from `Frob2Inputs`. -/
def stabInputsOfBaseB (B : GlobalCoreBase) (F : F2Model) (R : RedModel B.X F) (RC : RatCusps B.X)
    (ratCusp : ∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p) (RP : X1RedPic B.P R)
    (redPic : ∀ p, p.Prime → 5 ≤ p → X1RedPicLink RP p) (gon_37 : B.gon 37 = 18)
    (gon_41 : B.gon 41 = 22) (gon_43 : B.gon 43 = 24) (fdia : F2DiaLink F)
    (frob2In : Frob2.Frob2Inputs F) : StabInputs B.X F R :=
  StabInputs.ofBase B F R RC ratCusp RP redPic gon_37 gon_41 gon_43 fdia (Frob2.frob2_of frob2In)

/-- `GlobalCoreBase` with `closed` from `ClosedInputs` and `geom` from `X1GeomLinkB`
(`fixed_cm` from `CMInputs`). -/
def globalCoreBaseB (B : GlobalCoreBase) (closedIn : Closed.ClosedInputs B.X B.P B.gon)
    (geomB : FixedCM.X1GeomLinkB B.G) : GlobalCoreBase :=
  { B with closed := Closed.closed_of closedIn, geom := geomB.toLink }

/-- `SubcoverInputs` with `xh2` from `XH2LinkB` (the moduli step proved). -/
def subcoverInputsB (B : GlobalCoreBase) (F : F2Model) (R : RedModel B.X F)
    (red : ∀ t ∈ subcoverData, RedLinkAt R t.2.1) (RC : RatCusps B.X)
    (ratCusp : ∀ t ∈ subcoverData, RatCuspLink RC R t.2.1) (RP : X1RedPic B.P R)
    (redPic : ∀ t ∈ subcoverData, X1RedPicLink RP t.2.1) (M : XH2 B.Q F)
    (xh2B : ∀ t ∈ subcoverData,
      SubcoverMod.XH2LinkB R M t.2.1 ((t.2.1 - 1) / (2 * strOf t.2.1 (B.IsStrange t.2.1)))) :
    SubcoverInputs B :=
  ⟨F, R, red, RC, ratCusp, RP, redPic, M, fun t ht => (xh2B t ht).toLink⟩

/-- `FIMono` from `FIMonoInputs`. -/
theorem fiMonoB {X : X1Model} {F : F2Model} (FD : FIData X F) (I : FIMonoB.FIMonoInputs FD) :
    FIMono FD :=
  FIMonoB.fiMono_of I

/-- `CorBoundInputs` with `dyadic` from `DyadicInputs`. -/
def corBoundInputsB (W : ℕ → ℕ → Prop)
    (intersection : ∀ m M p : ℕ, 1 ≤ m → M.Prime → M ≠ 2 → m < M → p.Prime → 2 * m * M < p →
      ∀ u : ZMod M, (p : ZMod M) * u = 1 → EpsRankFull 2 M m u → W p m)
    (dyadicIn : Onecusp.DyadicInputsB W) (hasse : HasseWaterhouse2) : CorBoundInputs :=
  ⟨W, intersection, Onecusp.dyadic_ofB dyadicIn, hasse⟩

end Paper57.Stage3.Lemmas.Integration
