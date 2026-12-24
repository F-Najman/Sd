import Paper57.Stage3.Leaves.Bundles
import Paper57.Stage3.Leaves.Sanity
import Paper57.Stage3.Leaves.Joint

/-! Axiom audit of track F's Stage 3 results (`#print axioms`); output saved in
`logs/stage3/F/axioms.log`. -/

open Paper57.Stage3.Leaves

#print axioms CuspFrob.frob2_cusp_frob_of
#print axioms CuspFrob.Frob2InputsC.toFrob2Inputs
#print axioms CuspFrob.gdia9
#print axioms CuspFrob.y73_cusp_frob_of
#print axioms FiniteY73.finite_of
#print axioms CMFix.deg_le_ord
#print axioms CMFix.cm_fix_of
#print axioms CMField.cm_field_of
#print axioms Bundles.Y73InputsF.toY73Inputs
#print axioms Bundles.WeilInputsF.toWeilInputs
#print axioms Bundles.CMInputsF.toCMInputs
#print axioms Sanity.toyFrob2Cusp
#print axioms Sanity.toyY73Cusp
#print axioms Sanity.toyFin
#print axioms Sanity.toyCMFix
#print axioms Sanity.toyCMField
#print axioms Paper57.Stage3.Leaves.Joint.jLink
#print axioms Paper57.Stage3.Leaves.Joint.joint
