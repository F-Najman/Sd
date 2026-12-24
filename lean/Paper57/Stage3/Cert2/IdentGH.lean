import Paper57.Stage3.Cert2.FI53L7
import Paper57.Stage3.Cert2.FICusps43

/-!
# Paper 57, Stage 3, track G: the identifications without `deg1` (as track H's `Final2/IdentH.lean`)

The field `deg1` of `Ident53G` and `Ident43c` (the `𝔽₂`-rational cusps have degree `1`) follows from Stage 2's
`FI.ratCusp_deg` under `RatCuspLink RC R p` and `RedLinkAt R p`, which the endpoint has. `Ident53GH`, `Ident43cH`
are the structures without `deg1`; `toIdent53G`, `toIdent43c` restore them.
-/

namespace Paper57.Stage3.Cert2

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage2.Rel Paper57.Stage3.Cert

/-- `Ident53G` without `deg1`. -/
structure Ident53GH {X : X1Model} {F : F2Model} (FD : FIData X F) (orb : Bool → Multiset (F.Pt 53))
    (cusp : Fin 26 → F.Pt 53) : Prop where
  /-- (M) `c_k = ⟨g⟩^k c₀` is an `𝔽₂`-rational cusp of `X₁(53)_{𝔽₂}` -/
  rat : ∀ k, F.kind (cusp k) = FKind.ratCusp
  /-- (M) the `c_k` are distinct -/
  inj : Function.Injective cusp
  /-- (M) and they are all the rational cusps -/
  surj : ∀ c : F.Pt 53, F.kind c = FKind.ratCusp → ∃ k, cusp k = c
  /-- (M) the two orbits of `⟨10⟩` are the even and the odd cusps -/
  orb_eq : ∀ i, orb i = orbOf cusp i
  /-- (E/O)+(M), with (F) data: the criterion of `[DKSS, Prop. 5.3]` at key `53` (as `Ident53G.ident`) -/
  ident : ∀ m : Fin 26 → ℕ, ∑ k, m k = 21 → G53.Indep (ext26 m) →
    FD.FormalImm 53 key53 (FD.pushFD key53 (ratDiv cusp m))

theorem Ident53GH.toIdent53G {X : X1Model} {F : F2Model} {FD : FIData X F} {orb : Bool → Multiset (F.Pt 53)}
    {cusp : Fin 26 → F.Pt 53} {R : RedModel X F} {RC : RatCusps X} (hRC : RatCuspLink RC R 53)
    (hR : RedLinkAt R 53) (I : Ident53GH FD orb cusp) : Ident53G FD orb cusp :=
  { I with deg1 := fun k => ratCusp_deg hRC hR (I.rat k) }

/-- `Ident43c` without `deg1`. -/
structure Ident43cH {X : X1Model} {F : F2Model} (FD : FIData X F) (cuspH : Fin 21 → FD.Pt 43 16) :
    Prop where
  /-- (M) `π` (the identity of `X₁(43)`) maps each `𝔽₂`-rational cusp to one of the `c_k`, with
  multiplicity one -/
  push_rat : ∀ y : F.Pt 43, F.kind y = FKind.ratCusp → ∃ k, FD.pushF (k := 16) y = {cuspH k}
  /-- (E/O)+(M), with (F) data: the criterion of `[DKSS, Prop. 5.3]` (as `Ident43c.ident`) -/
  ident : ∀ m : Fin 21 → ℕ, ∑ k, m k = 16 → G43.Indep (ext21 m) →
    FD.FormalImm 43 16 (ratDivH43 cuspH m)

theorem Ident43cH.toIdent43c {X : X1Model} {F : F2Model} {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16}
    {R : RedModel X F} {RC : RatCusps X} (hRC : RatCuspLink RC R 43) (hR : RedLinkAt R 43)
    (I : Ident43cH FD cuspH) : Ident43c FD cuspH :=
  { I with deg1 := fun _ hy => ratCusp_deg hRC hR hy }

end Paper57.Stage3.Cert2
