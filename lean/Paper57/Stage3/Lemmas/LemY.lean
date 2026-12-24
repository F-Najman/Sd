import Paper57.Stage2.Rel.Core
import Paper57.Stage3.Lemmas.Y73
import Paper57.Stage3.Lemmas.Y89Gal

/-!
# Paper 57, Stage 3, track B: the Stage 2 structure `LemY` from narrower inputs

`Paper57.Stage2.Rel.LemY Q2` (`Stage2/Rel/Core.lean`, the (O) inputs `lem:Y73` and `lem:Y89` of
`RelInputs.lemY`) is proved here from
* `Y73Inputs Q2` (`Y73.lean`: (E) `lem:finite`, `lem:torsion` a), `prop:gonality` a), Mazur,
  `[NajmanBounds, Lemma 3.2]`, ordinary traces; (O) `lem:finite` for `J_Y` and the Frobenius action
  on the cusps; (M) model links; `lem:closed` on `Y` (`Closed.closed_abs`), the moduli step
  (`FrobPt.Valid.arith`) and the Frobenius arithmetic (`decide`) are proved),
* `Y89GInputs Q2` (`Y89Gal.lean`: (E) Mazur, `[NajmanVukorepa, Section 9.4]`; (O) the Weil
  pairing step up to `σ(ζ) = ζ^u`, `u ∈ U`, for `σ ∈ Gal(ℚ̄/ℚ(y))`; (M) residue fields; the
  inclusion `ℚ(ζ₈₉)^U ⊆ ℚ(y)` (infinite Galois theory) and the degree `[ℚ(ζ₈₉)^U : ℚ] = 4` are
  proved with mathlib),
* C's `X1GeomLink G` (`lem:CM`) and `X1QuotLink Q2` (M), and `Q2.gH p = 2` (as in `RelInputs.gH2`).
-/

namespace Paper57.Stage3.Lemmas

open Paper57.Stage2 Paper57.Stage2.Global

/-- The narrower inputs replacing the (O) field `RelInputs.lemY`. -/
structure LemYInputs {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the inputs of `lem:Y73` (`Y73.lean`) -/
  y73 : Y73.Y73Inputs Q2
  /-- the inputs of `lem:Y89`, Galois form (`Y89Gal.lean`) -/
  y89 : Y89.Y89GInputs Q2

/-- **`Stage2.Rel.LemY Q2`** (both fields `Y73` and `Y89`) from `LemYInputs`. -/
theorem lemY_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (hG : X1GeomLink G)
    (hQ : X1QuotLink Q2) (gH2 : ∀ p, Q2.gH p = 2) (I : LemYInputs Q2) : Rel.LemY Q2 :=
  ⟨Y73.Y73_of hG hQ (gH2 73) I.y73, Y89.Y89_of_gal hQ I.y89⟩

end Paper57.Stage3.Lemmas
