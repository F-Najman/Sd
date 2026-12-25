import Paper57.Stage3.Final
import Paper57.Stage4.Kato.Keys
import Paper57.Stage4.Kato.Y73

/-!
# Paper 57, Stage 4, track K: kernel check that the derivations fit the Stage 3 fields

The definitions below rebuild the Stage 3 endpoint structures (`Stage3/Final.lean`) with the fields
that track K derives replaced by the theorems, so the types are checked against the actual fields
(nothing here is used elsewhere; the generator does the integration):

* `core4With`: `Core4.lem_finite_gen := KatoCore4.lem_finite_gen`,
  `Core4.J1_finite := KatoCore4.J1_finite C.strange_orders`;
* `fiWith`: `FIInputs10.katoIn := KatoBundle4.toKatoBundle` (with the core's `KatoModel`, over the
  core's `P` and `LocalInputs10.heckeT`, `heckeNew`);
* `y73With`: `Y73Inputs.finite := y73_finite_of_orders` (in place of track F's `FiniteY73.finite_of` in
  `Leaves.Bundles.Y73InputsF.toY73Inputs`).
-/

namespace Paper57.Stage4.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage3 Paper57.Stage3.Unify
  Paper57.Stage3.Lemmas

/-- `Core4` with `lem_finite_gen` and `J1_finite` derived from `KatoCore4`. -/
def core4With (C : Core4) (K : KatoCore4 C.P C.IsStrange) : Core4 :=
  { C with
    lem_finite_gen := K.lem_finite_gen
    J1_finite := K.J1_finite C.strange_orders }

/-- `LocalInputs10.fi` with `katoIn` derived from `KatoBundle4` and the core's `KatoModel`. -/
def fiWith {C : Core4} (I : LocalInputs10 C) (N : NewformData C.toCore3.P)
    (M : KatoModel C.toCore3.P C.toCore3.IsStrange N) (B : KatoBundle4 I.fi.FD I.heckeT N) :
    FIInputs10 C.toCore3.X C.toCore3.F C.toCore3.R
      (excOf C.toCore3.F I.rep37 I.rep41 I.rep43 I.rep61 I.rep113) I.rel.orb53 :=
  { I.fi with katoIn := B.toKatoBundle M I.heckeNew }

/-- Track F's `Y73InputsF.toY73Inputs` with `finite` derived from `Y73KatoLink` and the core's
`KatoModel` instead of `FiniteY73.Y73FiniteLink`. -/
def y73With {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} {P : X1Pic X}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (hG : X1GeomLink G) (hQ : X1QuotLink Q2) (gH2 : Q2.gH 73 = 2) (hD : X1PicDia P)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (M : KatoModel P IsStrange N) (I : Leaves.Bundles.Y73InputsF Q2 P)
    (L : Y73KatoLink I.D P N) : Y73.Y73Inputs Q2 :=
  { I with
    finite := y73_finite_of_orders M hD hso L
    cusp_frob := Leaves.CuspFrob.y73_cusp_frob_of hG hQ gH2 I.s_piH I.cusp }

/-- `RelInputs10.lemYIn`'s inputs of `lem:Y73` with `finite` from `Y73KatoLink` (over `S.P`, with
the facts of `S` that `RelInputs10.toRelInputs9` uses). -/
def y73PlugS {X : X1Model} {F : F2Model} {R : RedModel X F} {S : Stab.StabInputs X F R}
    (I : RelInputs10 X F R S) (K : KatoCore4 S.P S.IsStrange)
    (L : Y73KatoLink I.lemYIn.y73F.D S.P K.N) : Y73.Y73Inputs I.Y2.toQuot :=
  y73With S.geom (Quot2Link.toQuotLink S.quot I.link2) rfl S.picDia S.strange_orders K.model
    I.lemYIn.y73F L

/-- The `P` and `IsStrange` of the stabiliser inputs over which `RelInputs10` is stated are the core's
(definitionally), so the core's `KatoCore4` serves `y73PlugS`. -/
theorem stab_P_IsStrange (C : Core4) (g37 : C.toCore3.gon 37 = 18) (g41 : C.toCore3.gon 41 = 22)
    (g43 : C.toCore3.gon 43 = 24) (fd : Stab.F2DiaLink C.toCore3.F) (fr : Frob2 C.toCore3.F) :
    (C.toCore3.stab g37 g41 g43 fd fr).P = C.P ∧
      HEq (C.toCore3.stab g37 g41 g43 fd fr).IsStrange C.IsStrange :=
  ⟨rfl, HEq.rfl⟩

end Paper57.Stage4.Kato
