import Paper57.Stage3.Lemmas.Onecusp
import Paper57.Stage3.Lemmas.LemY
import Paper57.Stage3.Narrow.DyadicLemma
import Paper57.Stage3.Narrow.WeilY89

/-!
# Paper 57, Stage 3, track D: bundles of track B's input structures with track D's narrowings

These do not import `Stage3/Final.lean`, so a regenerated `Final.lean` can use them:

* `DyadicInputsD W`: track B's `Onecusp.DyadicInputsB W` with `rest : DyadicRest W D` (containing the (O)
  field `dyadic_lemma`) replaced by `restB : DyadicLemma.DyadicRestB W D`; `DyadicInputsD.toB`.
* `LemYInputsD Q2`: track B's `LemYInputs Q2` with `y89 : Y89GInputs Q2` (containing the (O) field
  `weilGal`) replaced by `y89B : WeilY89.Y89GInputsB Q2`; `LemYInputsD.toLemYInputs`.
-/

namespace Paper57.Stage3.Narrow

open Paper57 Paper57.Stage2 Paper57.Stage2.Global

/-- Track B's `DyadicInputsB` with `rest` (containing the (O) field `dyadic_lemma`) replaced by
`DyadicRestB`. -/
structure DyadicInputsD (W : ℕ → ℕ → Prop) : Type 1 where
  /-- the data of `prop:dyadic` -/
  D : Paper57.Stage3.Lemmas.Dyadic.DyadicData
  /-- the narrower inputs of `lem:onecusp` ((E), (M)) -/
  oc : Paper57.Stage3.Lemmas.Onecusp.OnecuspInputs D
  /-- the other inputs of `prop:dyadic`, with `lem:dyadic` narrowed ((E), (M)) -/
  restB : DyadicLemma.DyadicRestB W D

/-- `DyadicInputsB` from `DyadicInputsD`. -/
def DyadicInputsD.toB {W : ℕ → ℕ → Prop} (I : DyadicInputsD W) :
    Paper57.Stage3.Lemmas.Onecusp.DyadicInputsB W :=
  ⟨I.D, I.oc, I.restB.toRest⟩

/-- Track B's `LemYInputs` with `y89` narrowed (`weilGal` replaced by `WeilInputs`). -/
structure LemYInputsD {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the inputs of `lem:Y73` -/
  y73 : Paper57.Stage3.Lemmas.Y73.Y73Inputs Q2
  /-- the inputs of `lem:Y89`, with the Weil-pairing step narrowed -/
  y89B : WeilY89.Y89GInputsB Q2

/-- `LemYInputs` from `LemYInputsD`. -/
def LemYInputsD.toLemYInputs {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : LemYInputsD Q2) :
    Paper57.Stage3.Lemmas.LemYInputs Q2 :=
  ⟨I.y73, I.y89B.toY89GInputs⟩

end Paper57.Stage3.Narrow
