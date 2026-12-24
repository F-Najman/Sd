import Paper57.Stage3.Cert2.FI43Jobs
import Paper57.Stage3.Cert2.FICusps43

/-!
# Paper 57, Stage 3, track G: the formal immersion at `(16, 43)`, kernel-checked

* `G43.fi43`: for every `m` of degree `16` on the `21` rational cusps of `X₁(43)_{𝔽₂}`, the jets at
  `∑ m_k c_k` (`degree16/export_combined_FI.m`, maps of `degree16/run_fi.py` line 4) are linearly independent over
  `𝔽₂` (`G43.Indep m`); `degree16/formal_immersion.json` `results[N=43]`, proved from the certificates of
  `FI43Cert{0..23}.lean` (`G43.jobs_ok`), the reduction `G43.indep_of_jobOK` (`FI43Basic.lean`) and the cover
  `G43.fi43_of` (`FI43Main.lean`); no record is used.
* `cusps43_of : Ident43c FD cuspH → (the 43 entry of `FICusps`, formerly the field `FIInputs10.cusps43`)`, and `fiCusps_of5`: `FICusps FD` from the five
  (M) identifications at `37, 43, 61, 67, 97` (no (F) entry left).
-/

namespace Paper57.Stage3.Cert2

/-- **The formal-immersion criterion at `(16, 43)`**, kernel-checked. -/
theorem G43.fi43 (m : ℕ → ℕ) (hsum : ∑ k ∈ Finset.range 21, m k = 16) : G43.Indep m :=
  G43.fi43_of G43.jobs_ok m hsum

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI Paper57.Stage3.Cert

/-- **The 43 entry of `FICusps`** (formerly the field `cusps43` of `FIInputs10`) from the identification `Ident43c` and `G43.fi43`. -/
theorem cusps43_of {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16}
    (I : Ident43c FD cuspH) :
    ∀ r ∈ cuspTable, r.p = 43 → ∀ C' : Multiset (F.Pt r.p),
      (∀ c ∈ C', F.kind c = FKind.ratCusp) → F.divDeg C' = r.deg →
        FD.FormalImm r.p r.key (FD.pushFD r.key C') :=
  cusps43_of' G43.jobs_ok I

/-- **`FICusps` from the five (M) identifications** (track C's `fiCusps_of4` with `h43 := cusps43_of I43`). -/
theorem fiCusps_of5 {X : X1Model} {F : F2Model} {FD : FIData X F} {cH43 : Fin 21 → FD.Pt 43 16}
    {cH97 : Fin 8 → FD.Pt 97 20} {cH67 : Fin 11 → FD.Pt 67 21} {cH61 : Fin 15 → FD.Pt 61 21}
    {cH37 : Fin 18 → FD.Pt 37 11} (I43 : Ident43c FD cH43) (I97 : Ident97 FD cH97) (I67 : Ident67 FD cH67)
    (I61 : Ident61 FD cH61) (I37 : Ident37c FD cH37) : FICusps FD :=
  fiCusps_of4 (cusps43_of I43) I97 I67 I61 I37

end Paper57.Stage3.Cert2
