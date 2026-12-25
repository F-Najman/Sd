import Paper57.Stage4.Comp.PushRat
import Paper57.Stage4.Comp.RelDG
import Paper57.Stage3.Final

/-!
# Paper 57, Stage 4, track M: the replacements in the context of the Stage 3 endpoint (typing test)

For the generator: given the components of `Stage3.LocalInputs10 C` that the Stage 4 fields need,
the Stage 3 fields are recovered with exactly their types.

| Stage 3 field (of `LocalInputs10` / `FIInputs10`) | Stage 4 fields | conversion |
|---|---|---|
| `fi.ident97 : Ident97H fi.FD fi.cH97` | `ident97S : Comp.Ident97S …`, `pr97 : Comp.PushRatLinkG fi.FD 97 20 8 5 fi.cH97` | `ident97_of` |
| `fi.ident67`, `fi.ident61` | likewise with `PushRatLinkG fi.FD 67 21 11 2`, `PushRatLinkG fi.FD 61 21 15 2` | `ident67_of`, `ident61_of` |
| `fi.ident37c`, `fi.ident43c`, `fi.ident61s` | `…S` and `PushRatLink0 fi.FD 37 11 18 2`, `PushRatLink0 fi.FD 43 16 21 3`, `PushRatLink0 fi.FD 61 key61fi 30 2` | `ident37c_of`, `ident43c_of`, `ident61s_of` |
| `relDH : RelD53InputsH rel.RD R RC fi.FD` | `relDM : Comp.RelD53InputsM rel.RD R RC fi.FD` | `relDH_of` |

The diamond facts come from the endpoint's `fdia : F2DiaLink F` and `equiv : F2Equiv F H` (fields of
`LocalInputs10` declared before `fi`), the premise at `53` from `link53`, the core's `picDia`, `lem_finite_gen`,
`strange_orders` and `heckeNew` (as in `LocalInputs10.toLocalInputs9`).
-/

namespace Paper57.Stage4.Comp.Integration

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.Hecke Paper57.Stage2.FI Paper57.Stage2.Rel Paper57.Stage3.Unify Paper57.Stage3
  Paper57.Stage4.Comp

variable {C : Core4} {H : HeckeF2 C.toCore3.F}

theorem ident97_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cH : Fin 8 → FD.Pt 97 20} (I : Ident97S FD cH)
    (L : PushRatLinkG FD 97 20 8 5 cH) : Paper57.Stage3.Final2.IdentH.Ident97H FD cH :=
  I.toHG L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

theorem ident67_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cH : Fin 11 → FD.Pt 67 21} (I : Ident67S FD cH)
    (L : PushRatLinkG FD 67 21 11 2 cH) : Paper57.Stage3.Final2.IdentH.Ident67H FD cH :=
  I.toHG L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

theorem ident61_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cH : Fin 15 → FD.Pt 61 21} (I : Ident61S FD cH)
    (L : PushRatLinkG FD 61 21 15 2 cH) : Paper57.Stage3.Final2.IdentH.Ident61H FD cH :=
  I.toHG L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

theorem ident37c_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cH : Fin 18 → FD.Pt 37 11} (I : Ident37cS FD cH)
    (L : PushRatLink0 FD 37 11 18 2 cH) : Paper57.Stage3.Final2.IdentH.Ident37cH FD cH :=
  I.toH0 L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

theorem ident43c_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cH : Fin 21 → FD.Pt 43 16} (I : Ident43cS FD cH)
    (L : PushRatLink0 FD 43 16 21 3 cH) : Paper57.Stage3.Cert2.Ident43cH FD cH :=
  I.toH0 L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

theorem ident61s_of (fdia : F2DiaLink C.toCore3.F) (equiv : F2Equiv C.toCore3.F H)
    {FD : FIData C.toCore3.X C.toCore3.F} {cusp : Fin 30 → FD.Pt 61 key61fi} (I : Ident61sS FD cusp)
    (L : PushRatLink0 FD 61 key61fi 30 2 cusp) : Paper57.Stage3.Cert3.Ident61sH FD cusp :=
  I.toH0 L (DiaAt.of fdia equiv (by norm_num) (by norm_num))

/-- The Stage 3 field `LocalInputs10.relDH` from the Stage 4 field `relDM`, with the premise at `53` derived as in
`LocalInputs10.toLocalInputs9`. -/
noncomputable def relDH_of {S : StabInputs C.toCore3.X C.toCore3.F C.toCore3.R} {RD : RelData S.Q C.toCore3.F}
    {FD : FIData C.toCore3.X C.toCore3.F} {heckeT : HeckeOps C.toCore3.P C.toCore3.F}
    (link53 : Paper57.Stage3.Kato.FILink53 FD C.toCore3.P heckeT)
    (heckeNew : HeckeNewCore C.toCore3.R H C.toCore3.P C.toCore3.RC C.toCore3.RP heckeT)
    (relDM : RelD53InputsM RD C.toCore3.R C.toCore3.RC FD) :
    Paper57.Stage3.Final2.RelDH.RelD53InputsH RD C.toCore3.R C.toCore3.RC FD :=
  relDM.toH
    (Paper57.Stage3.Kato.premise53_of_core link53 C.toCore3.picDia C.toCore3.lem_finite_gen
      C.toCore3.strange_orders heckeNew)
    (C.toCore3.ratCusp 53 (by norm_num) (by norm_num)) (RedLink.toAt C.toCore3.hR 53)

end Paper57.Stage4.Comp.Integration
