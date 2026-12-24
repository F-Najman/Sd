import Paper57.Stage3.Unify.Census

/-!
# Paper 57, Stage 3, track A: one model for Sections 4 and 5–6 (`Core3`, `LocalInputs8`)

Checkpoint task 1; review `review/2026-12-23-stage2-A2-adversarial.md`, S1. In the Stage 2 endpoint
`Stage2.Inputs = ⟨core : GlobalCore2, large : LargeInputs3 core, loc : LocalInputs7⟩` the local part
had its own curve model `loc.X` with a second witness link `loc.hX`, and `loc.stab : StabInputs`
restated track C's models and (E)/(O) inputs (`P`, `pic`, `picDia`, `G`, `geom`, `Q`, `quot`,
`mazur`, `IsStrange`, `strange_even`, `strange_orders`, `lem_finite_gen`, `J1_finite`, `gon`,
`gon_bound`, `gon_47`, `closed`); and `core.sub : SubcoverInputs` had its own models `F`, `R`,
`RC`, `RP` of `X₁(p)_{𝔽₂}`, of the specialisation, of the rational cusps and of the reduction of
classes, with their links restricted to `p = 97, 101, 193`, which the local part assumed again at
every prime.

Here one set of models serves the whole endpoint:

* `Core3` is track C's `GlobalCoreBase` (Section 4: `X`, `link`, `G`, `Q`, `P`, the strange
  characters, Mazur, `gon`, `lem:finite`, `lem:closed`, ...) together with the **shared** models of
  the reduction modulo `2` (`F`, `R`, `RC`, `RP`) and their links at every prime `p ≥ 5`
  (`hR : RedLink R`, `ratCusp`, `redPic`), and the two genuinely Section 4 inputs of
  `prop:subcover` (`M`, `xh2`). `Core3.toGlobalCore2` builds Stage 2's `GlobalCore2`; its
  `SubcoverInputs` takes `F`, `R`, `RC`, `RP` from the core, and the links at `97, 101, 193` are
  *derived* (`RedLink.toAt`, and the instances of `ratCusp`, `redPic`).
* `LocalInputs8 C` is parameterised by the core: `X = C.X`, the witness link is `C.link`, the
  reduction models are `C.F`, `C.R`, and the `lem:stab` inputs are `Core3.stab`, i.e. Stage 2's
  `StabInputs.ofBase C.toGlobalCoreBase ...`, so the only local `StabInputs` fields are the
  genuinely local ones: `gon_37`, `gon_41`, `gon_43` (E), `fdia` (M) and `frob2` (O). The census
  fields `Census113Link.frob2`, `MixCensusLink.frob2`, `Census61Link.ss15_fixed`,
  `Census43Link.cube_fixed`, `Census41Link.ss5_sq` are *derived* from `frob2` and `fdia`
  (`Unify/Census.lean`; review A2, S2).
* `LocalInputs8.toLocalInputs7` builds Stage 2's `LocalInputs7` (all other fields copied), and
  `Inputs8.toInputs` Stage 2's `Inputs`, so `main8` is `Stage2.main` applied to it.
  `Inputs8.toInputs_models` records that in the Stage 2 inputs so obtained the two parts share
  their models (`loc.X = core.X`, `loc.F = core.sub.F`, `loc.R = core.sub.R`, `loc.stab.P = core.P`,
  ...), by `rfl`.

Fields eliminated with respect to Stage 2 (`Stage2.Inputs`): `loc.X`, `loc.hX` (= `core.X`,
`core.link`); `loc.F`, `loc.R` (= `core.sub.F`, `core.sub.R`); the 19 fields of `loc.stab` shared
with track C (`P`, `pic`, `picDia`, `G`, `geom`, `Q`, `quot`, `mazur`, `RC`, `RP`, `IsStrange`,
`strange_even`, `strange_orders`, `lem_finite_gen`, `J1_finite`, `gon`, `gon_bound`, `gon_47`,
`closed`); `core.sub.red`, `core.sub.ratCusp`, `core.sub.redPic` (derived from the links at every
prime); the five census fields above; and, replaced by the one uniform (M) field
`equiv : F2Equiv C.F H` (`Unify/Census.lean`; review A3, W2), Stage 2's `equiv53 : HeckeEquiv`
(five fields, `dia_period` derived from `⟨-1⟩ = 1` and `2^26 ≡ -1 mod 53`), the per-level `deg_dia`
(at `37`, `41`, `43`, `113` and the nine ordinary-only levels), `A_dia` (at `41`, `43`, `61`, `113`),
`A_dia2` (at `73`, `89`, `109`) and `HeckeNew.A_dia`.
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.Hecke Paper57.Stage2.FI Paper57.Stage2.Rel

/-! ## The Section 4 core with the shared models of the reduction modulo `2` -/

/-- Track C's `GlobalCoreBase` (Section 4 apart from `prop:subcover` and `prop:large`) with the
models of the reduction modulo `2` shared by Section 4 (`prop:subcover`) and Sections 5–6, and the
inputs of `prop:subcover`. Categories: (E) external theorem, (O) original theory of the paper,
(M) model comparison, (F) finite evidence. -/
structure Core3 : Type 1 extends GlobalCoreBase where
  /-- Abstract data: the closed points of `X₁(p)_{𝔽₂}` (track A's model, shared). -/
  F : F2Model
  /-- Abstract data: the specialisation of closed points of `X₁(p)` modulo `2` (shared). -/
  R : RedModel X F
  /-- (M) specialisation preserves degree and commutes with the diamond operators, at every prime
  (track A's `RedLink`; Stage 2's `SubcoverInputs.red` at `97, 101, 193` is derived from it).
  OPEN (review A, should-fix 3): `Sieve.RedLink.red_dia` and `red_deg` are unguarded (all `p`, all
  `a`, no `p ∤ a`); they are consistent only under the convention `⟨a⟩ := ⟨a mod p⟩` with `⟨0⟩` a
  fixed map (e.g. `⟨a⟩ := id` on `X` and `F` when `p ∣ a`), and for composite or small `p` the types
  are junk. `Global.RedLinkAt.red_dia` is guarded; guarding the Stage 2 structure would remove the
  convention (a Stage 2 edit). -/
  hR : RedLink R
  /-- Abstract data: the rational cusps (shared). -/
  RC : RatCusps X
  /-- (M) `RatCuspLink` at every prime `p ≥ 5` (rational cusps are cusps of degree `1`, permuted
  freely by `Δ(p)`, `Δ(p)` preserves the non-cuspidal points, every `𝔽₂`-rational cusp is the
  reduction of a rational cusp). Stage 2's `SubcoverInputs.ratCusp` is an instance. -/
  ratCusp : ∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p
  /-- Abstract data: divisor classes on `X₁(p)_{𝔽₂}` and the reduction of classes (shared). -/
  RP : X1RedPic P R
  /-- (M) `redP_cls` and (E) `red_inj` (`lem:torsion` d), `[NNWZZ, Theorem 1.6]`), at every
  prime `p ≥ 5`. Stage 2's `SubcoverInputs.redPic` is an instance. -/
  redPic : ∀ p, p.Prime → 5 ≤ p → X1RedPicLink RP p
  /-- Abstract data: `X_H` modulo `2`, for the `H` of `Q` (of order `(p-1)/(2 str(p))`). -/
  M : XH2 Q F
  /-- (M, E; the moduli step (O/M) of `lem:subcover`) the inputs of `lem:subcover`, see
  `XH2Link`, at `p = 97, 101, 193`, with `h = (p-1)/(2 str(p)) = #H`. -/
  xh2 : ∀ t ∈ subcoverData,
    XH2Link R M t.2.1 ((t.2.1 - 1) / (2 * strOf t.2.1 (IsStrange t.2.1)))

namespace Core3

/-- Stage 2's `SubcoverInputs` from the shared models: `red`, `ratCusp`, `redPic` at
`97, 101, 193` are derived. -/
def sub (C : Core3) : SubcoverInputs C.toGlobalCoreBase where
  F := C.F
  R := C.R
  red := fun t _ => RedLink.toAt C.hR t.2.1
  RC := C.RC
  ratCusp := fun t ht => C.ratCusp t.2.1 (num_check t ht).1 (num_check t ht).2.2.2.1
  RP := C.RP
  redPic := fun t ht => C.redPic t.2.1 (num_check t ht).1 (num_check t ht).2.2.2.1
  M := C.M
  xh2 := C.xh2

/-- Stage 2's `GlobalCore2` from `Core3`. -/
def toGlobalCore2 (C : Core3) : GlobalCore2 where
  toGlobalCoreBase := C.toGlobalCoreBase
  sub := C.sub

/-- The inputs of the `lem:stab` arguments, built from the core by Stage 2's `StabInputs.ofBase`:
everything except `gon_37`, `gon_41`, `gon_43`, `fdia` and `frob2` is the core's. -/
def stab (C : Core3) (gon_37 : C.gon 37 = 18) (gon_41 : C.gon 41 = 22) (gon_43 : C.gon 43 = 24)
    (fdia : F2DiaLink C.F) (frob2 : Frob2 C.F) : StabInputs C.X C.F C.R :=
  StabInputs.ofBase C.toGlobalCoreBase C.F C.R C.RC C.ratCusp C.RP C.redPic gon_37 gon_41 gon_43
    fdia frob2

end Core3

/-! ## `LocalInputs8` -/

/-- The inputs of Sections 5 and 6 over the models of the core `C`. Compared with Stage 2's
`LocalInputs7`: no `X`, `hX`, `F`, `R` (they are `C.X`, `C.link`, `C.F`, `C.R`); `stab` is
`C.stab gon_37 gon_41 gon_43 fdia frob2` (Stage 2's `StabInputs.ofBase`); the census structures at
`113`, `73/89/109`, `61`, `43`, `41` are the narrower `Census113Core`, `MixCensusCore`,
`Census61Core`, `Census43Core`, `Census41Core`. All other fields are those of `LocalInputs7`, with
the same categories. -/
structure LocalInputs8 (C : Core3) : Type 1 where
  /-- Hecke operators and principal divisors on `X₁(p)_{𝔽₂}` -/
  H : HeckeF2 C.F
  /-- the exceptional ordinary closed points of Table 7 -/
  E : ExcSets C.F
  /-- (E) `prop:gonality` b) (`[DvH, Table 1]`): `gon_ℚ X₁(37) = 18`. -/
  gon_37 : C.gon 37 = 18
  /-- (E) `prop:gonality` b) (`[varivoda, Theorem D]`): `gon_ℚ X₁(41) = 22`. -/
  gon_41 : C.gon 41 = 22
  /-- (E) `prop:gonality` b) (`[varivoda, Theorem D]`): `gon_ℚ X₁(43) = 24`. -/
  gon_43 : C.gon 43 = 24
  /-- (M) the diamond operators on `X₁(p)_{𝔽₂}` form an action of `(ℤ/pℤ)^×` and depend only on
  `a mod p` (`F2DiaLink`; for `p ∣ a` the convention `⟨a⟩ := ⟨a mod p⟩ = ⟨0⟩`, with `⟨0⟩` any
  map, makes `dia_mod` true; review A2, W1). OPEN (review A, should-fix 3): `Stab.F2DiaLink.dia_mod`
  is unguarded (all `a`, `b`, no `p ∤ a`) and holds only under that convention. -/
  fdia : F2DiaLink C.F
  /-- (O) `lem:frob2` (`sections/05_local.tex`): `⟨2⟩` fixes every supersingular closed point and
  every non-rational cusp of `X₁(p)_{𝔽₂}`, for every prime `p ≥ 5`. -/
  frob2 : Frob2 C.F
  /-- (M) the diamond operators on `X₁(p)_{𝔽₂}` preserve degree and kind, `⟨-1⟩ = 1`, `A_q` commutes
  with them and they preserve principal divisors, for every prime `p ≥ 5` (`F2Equiv`; replaces
  Stage 2's `equiv53` and the per-level `deg_dia`, `A_dia`, `A_dia2`, `HeckeNew.A_dia`) -/
  equiv : F2Equiv C.F H
  /-- the closed point of `X₁(53)_{𝔽₂}` of each census source -/
  rep53 : ℕ → C.F.Pt 53
  /-- (M/F) the census of `X₁(53)_{𝔽₂}` in degree `≤ 21` -/
  census53 : Census53Link C.F rep53
  /-- (F) the non-principality records of the sieve at `53` -/
  records53 : Records53 C.F H rep53
  /-- the closed point of each census source at the ordinary-only levels -/
  repOrd : (L : OrdLevel) → ℕ → C.F.Pt L.p
  /-- (M/F) the censuses at the ordinary-only levels -/
  censusOrd : ∀ L ∈ OrdLevels.all, OrdCensusCore C.F L (repOrd L)
  /-- (F) the type records of the sieve at the ordinary-only levels -/
  recordsOrd : ∀ L ∈ OrdLevels.all, OrdRecords C.F H L (repOrd L)
  /-- the closed point of each census source at `73, 89, 109` -/
  repMix : (L : MixLevel) → ℕ → C.F.Pt L.p
  /-- (M/F) the censuses at `73, 89, 109` (without `lem:frob2`, which is `frob2`) -/
  censusMix : ∀ L ∈ MixLevels.all, MixCensusCore C.F H L (repMix L)
  /-- (F) the records of the sieve at `73, 89, 109` -/
  recordsMix : ∀ L ∈ MixLevels.all, MixRecords C.F H L (repMix L)
  /-- the closed point of each census source at `61` -/
  rep61 : ℕ → C.F.Pt 61
  /-- (M/F) the census at `61` (`ss15_fixed` is derived from `frob2`) -/
  census61 : Census61Core C.F H E rep61
  /-- (F) the records of the sieve at `61` -/
  records61 : Records61 C.F H rep61
  /-- the closed point of each census source at `97` -/
  rep97 : ℕ → C.F.Pt 97
  /-- (M/F) the census at `97` -/
  census97 : Census97Link C.F rep97
  /-- (F) the type records of the sieve at `97` -/
  records97 : Records97 C.F H rep97
  /-- the closed point of each census source at `41` -/
  rep41 : ℕ → C.F.Pt 41
  /-- (M/F) the census at `41` (`ss5_sq` is derived from `frob2`) -/
  census41 : Census41Core C.F H E rep41
  /-- (F) the records of the sieve at `41` -/
  records41 : Records41 C.F H rep41
  /-- the closed point of each census source at `43` -/
  rep43 : ℕ → C.F.Pt 43
  /-- (M/F) the census at `43` (`cube_fixed` is derived from `frob2`) -/
  census43 : Census43Core C.F H E rep43
  /-- (F) the records of the sieve at `43` -/
  records43 : Records43 C.F H rep43
  /-- the closed point of each census source at `113` -/
  rep113 : ℕ → C.F.Pt 113
  /-- (M/F) the census at `113` (its `frob2` is `frob2`; `exc_fix` is derived from `fix.o8`) -/
  census113 : Census113Core C.F H E rep113
  /-- (F) the records of the sieve at `113` -/
  records113 : Records113 C.F H rep113
  /-- the closed point of each census source at `37` -/
  rep37 : ℕ → C.F.Pt 37
  /-- (M/F) the census at `37` -/
  census37 : Census37Core C.F E rep37
  /-- (F) + (M) the records of the sieve at `37` -/
  records37 : Records37 C.F H rep37
  /-- (F) the stabiliser facts for the exceptional ordinary points (see `StabFix`; they bound the
  sets `E.*` from above, the census fields `o*_orbit` from below; review A2, W4, W5: the log lines
  are `audit11/stabilizers.log:5–8` at `37`, `degree16/stabilizers.log:8–9` at `43`,
  `degree16/stabilizers.log:20–22` at `113` (`gen8`: `degree=8 orbit=28 diamond=98`, `98 ≡ -128`),
  `degree21/relative61_o20_independent.json` at `61`) -/
  fix : StabFix C.F E rep113
  /-- Abstract data (track A3): the Hecke correspondences `T_q` for odd `q` (over `ℚ`, on the
  core's `Pic p`, and over `𝔽₂`). -/
  heckeT : HeckeOps C.P C.F
  /-- (E, M) track A3: the new facts of `lem:hecke` (`HeckeNew`), on the core's models. -/
  heckeNew : HeckeNewCore C.R H C.P C.RC C.RP heckeT
  /-- (F) + (M) the explicit points behind `O₁₄` at `41` (`Lift41`): (F) the degree `14` and the
  existence of the lift (`degree15/known41_lifting.log`, `degree15/lift41_charzero.log`), (M) that
  the reduction of the closed point is `{y}`. True for all of `E.O14_41` because it is the single
  orbit of source `79` (`Census41Core.o14_orbit`), the other lifts being diamond translates
  (review A2, W3). -/
  lift41 : Lift41 C.X C.F C.R E
  /-- (E/O, O, M, F) track A5's `RelInputs` over `Core3.stab` (`lem:relD`, the records at `53` and
  `(22, 61)`, `lem:Y73`, `lem:Y89`). -/
  rel : RelInputs C.X C.F C.R (C.stab gon_37 gon_41 gon_43 fdia frob2)
  /-- (E/O, O, E, F, F+M, M) track A4's formal-immersion inputs (`FIInputs7`). -/
  fi : FIInputs7 C.X C.F C.R E rel.orb53
  /-- (data, (E) `[MSD, Section 5]`, (F)+(M)) track A5's `P37Inputs` over `Core3.stab`. -/
  p37 : P37Inputs C.X C.F C.R (C.stab gon_37 gon_41 gon_43 fdia frob2)

namespace LocalInputs8

variable {C : Core3}

/-- The `lem:stab` inputs of `I` (Stage 2's `StabInputs.ofBase` of the core). -/
def stab (I : LocalInputs8 C) : StabInputs C.X C.F C.R :=
  C.stab I.gon_37 I.gon_41 I.gon_43 I.fdia I.frob2

/-- **Stage 2's `LocalInputs7` from `LocalInputs8`**: `X`, `hX`, `F`, `R`, `hR` are the core's,
`stab` is `Core3.stab`, the five census fields are derived from `frob2` and `fdia`
(`Census113Core.toLink`, `MixCensusCore.toLink`, `Census61Core.toLink`, `Census43Core.toLink`,
`Census41Core.toLink`), all other fields are copied. -/
def toLocalInputs7 (I : LocalInputs8 C) : LocalInputs7 where
  X := C.X
  F := C.F
  R := C.R
  H := I.H
  E := I.E
  rep53 := I.rep53
  hX := C.link
  hR := C.hR
  equiv53 := equiv53_of I.equiv I.fdia
  census53 := I.census53
  records53 := I.records53
  repOrd := I.repOrd
  censusOrd := fun L hL => (I.censusOrd L hL).toLink hL I.equiv
  recordsOrd := I.recordsOrd
  repMix := I.repMix
  censusMix := fun L hL => (I.censusMix L hL).toLink hL I.equiv I.frob2
  recordsMix := I.recordsMix
  rep61 := I.rep61
  census61 := I.census61.toLink I.equiv I.fdia I.frob2
  records61 := I.records61
  rep97 := I.rep97
  census97 := I.census97
  records97 := I.records97
  rep41 := I.rep41
  census41 := I.census41.toLink I.equiv I.fdia I.frob2
  records41 := I.records41
  rep43 := I.rep43
  census43 := I.census43.toLink I.equiv I.fdia I.frob2
  records43 := I.records43
  rep113 := I.rep113
  census113 := I.census113.toLink I.equiv I.fdia I.frob2 I.fix.o8
  records113 := I.records113
  rep37 := I.rep37
  census37 := I.census37.toLink I.equiv
  records37 := I.records37
  stab := I.stab
  fix := I.fix
  heckeT := I.heckeT
  heckeNew := I.heckeNew.toHeckeNew I.equiv
  lift41 := I.lift41
  rel := I.rel
  fi := I.fi
  p37 := I.p37

/-- The local exclusion (Sections 5 and 6) from `LocalInputs8`. -/
theorem local_exclusion (I : LocalInputs8 C) {d p : ℕ} (h : IsLocal d p) : p ∉ S d :=
  I.toLocalInputs7.local_exclusion7 h

end LocalInputs8

/-! ## The endpoint with one model -/

/-- The inputs of Theorem 1.1 with one set of models: the core `Core3` (Section 4 with the shared
models of the reduction modulo `2`), the rest of `prop:large` (`LargeInputs3`, unchanged), and the
local inputs over the core. -/
structure Inputs8 : Type 1 where
  /-- Section 4 apart from `prop:large`, with the shared models (tracks C, A) -/
  core : Core3
  /-- the remaining inputs of `prop:large` (tracks C, C2), unchanged -/
  large : Bound.LargeInputs3 core.toGlobalCore2
  /-- Sections 5 and 6 over the core's models -/
  loc : LocalInputs8 core

namespace Inputs8

/-- Stage 2's `Inputs` from `Inputs8`. -/
def toInputs (I : Inputs8) : Stage2.Inputs := ⟨I.core.toGlobalCore2, I.large, I.loc.toLocalInputs7⟩

/-- **One model**: in the Stage 2 inputs built from `Inputs8`, the Section 4 part and the Sections
5–6 part share the curve, the witness link, the reduction models, the divisor classes, the geometric
points, the quotients, the rational cusps, the class reduction, the strange characters and the
gonality. -/
theorem toInputs_models (I : Inputs8) :
    I.toInputs.loc.X = I.toInputs.core.X ∧ I.toInputs.loc.hX = I.toInputs.core.link ∧
    I.toInputs.loc.F = I.toInputs.core.sub.F ∧ I.toInputs.loc.R = I.toInputs.core.sub.R ∧
    I.toInputs.loc.stab.P = I.toInputs.core.P ∧ I.toInputs.loc.stab.G = I.toInputs.core.G ∧
    I.toInputs.loc.stab.Q = I.toInputs.core.Q ∧ I.toInputs.loc.stab.RC = I.toInputs.core.sub.RC ∧
    I.toInputs.loc.stab.RP = I.toInputs.core.sub.RP ∧
    I.toInputs.loc.stab.IsStrange = I.toInputs.core.IsStrange ∧
    I.toInputs.loc.stab.gon = I.toInputs.core.gon :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 1.1 (`thm:main`), as printed, from `Inputs8` (`Stage2.main` on `toInputs`). -/
theorem main8 (I : Inputs8) :
    S 9 = P 31 ∧ S 11 = P 31 ∧
    S 10 = P 37 ∧ S 13 = P 37 ∧ S 16 = P 37 ∧
    S 12 = P 37 ∪ {43} ∧ S 15 = P 37 ∪ {43} ∧
    S 14 = P 43 ∧ S 17 = P 43 ∧ S 18 = P 43 ∧ S 19 = P 43 ∧
    S 20 = P 47 ∪ {61} ∧
    S 21 = P 47 ∧
    S 22 = P 53 ∪ {67} :=
  Stage2.main I.toInputs

end Inputs8

end Paper57.Stage3.Unify
