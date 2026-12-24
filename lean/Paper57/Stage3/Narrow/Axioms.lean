import Paper57.Stage3.Narrow.Integration
import Paper57.Stage3.Narrow.Sanity

/-! Axiom audit of track D's Stage 3 results (`#print axioms`); output saved in
`logs/stage3/D/axioms.log`. -/

open Paper57.Stage3.Narrow

#print axioms DyadicLemma.surj_of_indep
#print axioms DyadicLemma.exists_cot
#print axioms DyadicLemma.dyadic_lemma_of
#print axioms DyadicLemma.DyadicRestB.toRest
#print axioms WeilY89.neg_one_mem_U89
#print axioms WeilY89.WeilPt.Valid.span
#print axioms WeilY89.WeilPt.Valid.prim
#print axioms WeilY89.WeilPt.Valid.gal
#print axioms WeilY89.weilGal_of
#print axioms WeilY89.Y89GInputsB.toY89GInputs
#print axioms Intersection.intersection_of
#print axioms FIbRelD.fib_of
#print axioms FIbRelD.relative_of
#print axioms FIbRelD.relD53_of
#print axioms DyadicInputsD.toB
#print axioms LemYInputsD.toLemYInputs
#print axioms Sanity.toyClosedInputs
#print axioms Sanity.toyWeil_valid
#print axioms Sanity.toyY73Inputs
