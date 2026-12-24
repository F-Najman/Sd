import Paper57.Stage3.Final
import Paper57.Stage3.Narrow.Bundles
import Paper57.Stage3.Narrow.Intersection
import Paper57.Stage3.Narrow.FIbRelD

/-!
# Paper 57, Stage 3, track D: how the narrower inputs plug into the endpoint structures

Type-checked integration (nothing here is used by `Stage3/Main.lean`; since a437d58 the generated
`Stage3/Final.lean` contains these replacements). For each field of `Final.lean` (or of a `Lemmas` structure it contains) that track
D narrows, the replacement structure and the theorem with exactly the field type:

| field | replaced by | theorem |
|---|---|---|
| `DyadicRest.dyadic_lemma` (in `CorBoundInputs4.dyadicIn.rest`) | `DyadicRestB W D` (bundled: `DyadicInputsD`) | `DyadicRestB.toRest` (`dyadic_lemma_of`), `DyadicInputsD.toB` |
| `Y89GInputs.weilGal` (in `RelInputs10.lemYIn.y89`) | `Y89GInputsB Q2` (bundled: `LemYInputsD`) | `Y89GInputsB.toY89GInputs` (`weilGal_of`), `LemYInputsD.toLemYInputs` |
| `CorBoundInputs4.intersection` | `IntersectionInputs WindIndep` | `intersection_of` |
| `FIInputs10.fib` | `FIbInputs FD monoIn.D` | `fib_of monoIn` |
| `RelInputs10.relD` | `RelD53Inputs RD R S.RC` | `relD53_of` |
-/

namespace Paper57.Stage3.Narrow

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.FI Paper57.Stage2.Rel Paper57.Stage2.Bound Paper57.Stage3 Paper57.Stage3.Unify

/-- `CorBoundInputs4` (generated `Final.lean`, which now contains track D's narrowed
`intersectionIn` and `dyadicIn`) gives Stage 2's `CorBoundInputs` (type check; the former
`CorBoundInputs5` of this module is now `CorBoundInputs4` itself, Stage 3 review of track D, M1). -/
example (C : CorBoundInputs4) : CorBoundInputs := C.toCorBoundInputs

/-- `RelInputs10.relD` from `RelD53Inputs` (type check). -/
example {X : X1Model} {F : F2Model} {R : RedModel X F} {S : StabInputs X F R} (RD : RelData S.Q F)
    (I : FIbRelD.RelD53Inputs RD R S.RC) : RelD53 RD R S.RC :=
  FIbRelD.relD53_of I

/-- `FIInputs10.fib` from `FIbInputs` over the field `monoIn` (type check). -/
example {X : X1Model} {F : F2Model} (FD : FIData X F)
    (monoIn : Paper57.Stage3.Lemmas.FIMonoB.FIMonoInputs FD) (I : FIbRelD.FIbInputs FD monoIn.D) :
    ∀ pk ∈ fiKeys, LemFIbAt FD pk.1 pk.2 :=
  FIbRelD.fib_of monoIn I

end Paper57.Stage3.Narrow
