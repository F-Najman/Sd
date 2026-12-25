import Paper57.Stage4.Main
import Paper57.Stage3.Main
import Paper57.Stage3.Unify.Axioms
set_option pp.fullNames true
set_option pp.proofs false
#check @Paper57.Stage3.main
#check @Paper57.Stage3.mem_S_iff
#check @Paper57.Stage3.claimed_subset_S
#print Paper57.Stage3.Inputs
#print Paper57.Stage3.Core4
#print Paper57.Stage3.LocalInputs10
#print Paper57.Stage3.RelInputs10
#print Paper57.Stage3.FIInputs10
#print Paper57.Stage3.LargeInputs4
#print Paper57.Stage3.CorBoundInputs4
#print axioms Paper57.Stage3.main
#print axioms Paper57.Stage3.mem_S_iff
#print axioms Paper57.Stage3.claimed_subset_S
#print axioms Paper57.Stage3.Inputs.toInputs9
#print axioms Paper57.Stage3.Core4.toCore3
#print axioms Paper57.Stage3.LocalInputs10.toLocalInputs9
#print axioms Paper57.Stage3.RelInputs10.toRelInputs9
#print axioms Paper57.Stage3.FIInputs10.toFIInputs9
#print axioms Paper57.Stage3.LargeInputs4.toLargeInputs3
#print axioms Paper57.Stage3.Unify.Inputs9.main9
#print axioms Paper57.Stage3.Unify.LocalInputs9.toLocalInputs4
#print axioms Paper57.Stage3.Lemmas.Y73.Y73_of
#print axioms Paper57.Stage3.Lemmas.Y89.Y89_of_gal
#print axioms Paper57.Stage3.Lemmas.Y89.finrank_K89
#print axioms Paper57.Stage3.Lemmas.lemY_of
#print axioms Paper57.Stage3.Lemmas.Frob2.frob2_of
#print axioms Paper57.Stage3.Lemmas.FixedCM.fixed_cm_of
#print axioms Paper57.Stage3.Lemmas.Closed.closed_of
#print axioms Paper57.Stage3.Lemmas.FIMonoB.fiMono_of
#print axioms Paper57.Stage3.Lemmas.Onecusp.dyadic_ofB
#print axioms Paper57.Stage3.Cert.rec53_of
#print axioms Paper57.Stage3.Cert.fi37_of
#print axioms Paper57.Stage3.Cert.fi43_of
#print axioms Paper57.Stage3.Cert.fiCusps_of4
#print axioms Paper57.Stage3.Narrow.DyadicLemma.dyadic_lemma_of
#print axioms Paper57.Stage3.Narrow.WeilY89.weilGal_of
#print axioms Paper57.Stage3.Narrow.Intersection.intersection_of
#print axioms Paper57.Stage3.Narrow.FIbRelD.fib_of
#print axioms Paper57.Stage3.Narrow.FIbRelD.relD53_of
#print axioms Paper57.Stage3.Narrow.FIbRelD.relative_of
#print axioms Paper57.Stage3.Nonstrange.nonstrange_strangeOrd
#print axioms Paper57.Stage3.Nonstrange.linearIndependent_krylov_of_padeCert
#print axioms Paper57.Stage3.Nonstrange.linearIndependent_krylov_lift
#print axioms Paper57.Stage3.Nonstrange.span_krylov_eq_top
#print axioms Paper57.Stage3.Leaves.CuspFrob.frob2_cusp_frob_of
#print axioms Paper57.Stage3.Leaves.CuspFrob.y73_cusp_frob_of
#print axioms Paper57.Stage3.Leaves.FiniteY73.finite_of
#print axioms Paper57.Stage3.Leaves.CMFix.cm_fix_of
#print axioms Paper57.Stage3.Leaves.CMField.cm_field_of
#print axioms Paper57.Stage3.LemYInputsF.toD
#print axioms Paper57.Stage3.X1GeomLinkBF.toB
#print axioms Paper57.Stage3.Final2.RelDH.relD53_ofH
#print axioms Paper57.Stage3.Final2.DyadicH.DyadicInputsH.toD
#print axioms Paper57.Stage3.Final2.NonstrangeH.NonstrangeInputsH.toInputs
#print axioms Paper57.Stage3.Final2.IdentH.Ident97H.toIdent97
#print axioms Paper57.Stage3.Final2.IdentH.Ident53H.toIdent53
#print axioms Paper57.Stage3.Cert3.fi61_ofH
#print axioms Paper57.Stage3.Cert3.I61.fi61s
#print axioms Paper57.Stage3.Cert2.fi53L7_of
#print axioms Paper57.Stage3.Cert2.cusps43_of
#print axioms Paper57.Stage3.Kato.premise37_of
#print axioms Paper57.Stage3.Kato.premise53_of_core
#print axioms Paper57.Stage3.Kato.KatoBundle.premise_cusps
#print axioms Paper57.Stage3.Kato.KatoBundle.premise61
-- the Stage 2 endpoint is unchanged
#check @Paper57.Stage2.main
#print axioms Paper57.Stage2.main
-- definitions must be the frozen ones
#print Paper57.S
#print Paper57.claimed
#print Paper57.PointOfOrder

-- Stage 4 and its conversion to the previous endpoint
#check @Paper57.Stage4.main
#check @Paper57.Stage4.mem_S_iff
#check @Paper57.Stage4.claimed_subset_S
#print Paper57.Stage4.Inputs
#print Paper57.Stage4.Core5
#print Paper57.Stage4.LocalInputs11
#print Paper57.Stage4.Geom.tcModel
#check @Paper57.Stage4.Geom.yOnePoint
#print axioms Paper57.Stage4.main
#print axioms Paper57.Stage4.mem_S_iff
#print axioms Paper57.Stage4.claimed_subset_S
#print axioms Paper57.Stage4.Inputs.toStage3
#print axioms Paper57.Stage4.Core5.toCore4
#print axioms Paper57.Stage4.Geom.redLink_tcModel_of
#print axioms Paper57.Stage4.Geom.junkX_tcModel_eq
#print axioms Paper57.Stage4.Sieve.records37_of
#print axioms Paper57.Stage4.Sieve.records41_of
#print axioms Paper57.Stage4.Sieve.records43_of
#print axioms Paper57.Stage4.Sieve.not_principal_of_ident
#print axioms Paper57.Stage4.LocalInputs11.toLocalInputs10
#print axioms Paper57.Stage4.LargeInputs5.toLargeInputs4
#print axioms Paper57.Stage4.Geom.tcModel_link
#print axioms Paper57.Stage4.Geom.finrank_res_dvd
#print axioms Paper57.Stage4.Geom.finrank_res_pos
#print axioms Paper57.Stage4.Geom.tcGeom_valid
#print axioms Paper57.Stage4.Geom.Y1Cl.card_geom
#print axioms Paper57.Stage4.Geom.Y1Cl.exists_gal
#print axioms Paper57.Stage4.X1GeomLinkBG.toBF
#print axioms Paper57.Stage4.Geom.tcGeom_cl_gdia
#print axioms Paper57.Stage4.Geom.tcGeom_gdia_mul
#print axioms Paper57.Stage4.Geom.tcGeom_gdia_pm1
#print axioms Paper57.Stage4.Geom.yOne_gmor_gstep
#print axioms Paper57.Stage4.Geom.tdia_mul
#print axioms Paper57.Stage4.Geom.tdia_map
#print axioms Paper57.Stage4.Kato.KatoCore4.lem_finite_gen
#print axioms Paper57.Stage4.Kato.KatoCore4.J1_finite
#print axioms Paper57.Stage4.Kato.KatoBundle4.toKatoBundle
#print axioms Paper57.Stage4.Comp.Integration.relDH_of
#print axioms Paper57.Stage4.Comp.fF_zero_of
#print axioms Paper57.Stage4.Comp.Ident97S.toHG
#print axioms Paper57.Stage4.Comp.Ident61sS.toH0
#print axioms Paper57.Stage4.FIInputs11.toFIInputs10
#print axioms Paper57.Stage4.Sieve.CanonicalRing.not_principal_sub_of_injective
#print axioms Paper57.Stage4.Sieve.not_principal_of_ker
#print axioms Paper57.Stage4.Sieve.not_principal_of_injective
#print axioms Paper57.Stage4.Sieve.injective_of_ker
#print axioms Paper57.Stage4.Sieve.not_principal_of_check
#print axioms Paper57.Stage4.Sieve.not_principal_sieveDiv_dia
#print axioms Paper57.Stage4.Sieve.L37.certs_check
#print axioms Paper57.Stage4.Sieve.pair_all
#print axioms Paper57.Stage4.Sieve.L41.certs_check
#print axioms Paper57.Stage4.Sieve.L43.certs_check
#print axioms Paper57.Stage4.S_eq_claimed
#print axioms Paper57.Stage4.Geom.witnessCl_deg_dvd
#print axioms Paper57.Stage4.Sieve.L41p.certs_check
#print axioms Paper57.Stage4.Sieve.L41m.certs_check
#print axioms Paper57.Stage4.Sieve.L43p.certs_check
#print axioms Paper57.Stage4.Sieve.L43m.certs_check
