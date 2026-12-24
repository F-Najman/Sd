import Paper57.Stage3.Unify.Exc

/-!
# Paper 57, Stage 3, track A: `LocalInputs9`, one model and the review fixes

`LocalInputs9 C` is `LocalInputs8 C` (`Unify/Local8.lean`: the models of the core `C : Core3`, the
`lem:stab` inputs from `StabInputs.ofBase`, the census fields derived from `lem:frob2`) with the
formal-immersion and relative inputs replaced by the restricted and rerouted `FIInputs9` and
`RelInputs9` of `Unify/FIRel.lean` (reviews A4 S1–S7, A5 S1–S4):

* `(22, 61)` of `prop:cusps` goes through `lem:fi` b) with the record `FI61` and the explicit premise
  `premise61` ((E)+(F), `degree21/verify_sharp61_finite.m`), not through `lem:relD`;
* `FILink`, `LemFIb`, `FIMono` are assumed only at the keys used, `lem:relD` only at
  `(53, key53, 21, 1)`;
* the premises carry their categories ((E)+(F) at the cusp keys, at `43` and at `61`);
* `Lift37`, `Lift43` lose the unused conjunct; the provenance of `lift37` is
  `audit11/stabilizers.log:12`.

and with the exceptional sets of Table 7 **defined** as the orbits of the census sources
(`Unify/Exc.lean`, `excOf`; no datum `E : ExcSets`): the ten census orbit fields hold by definition,
the stabiliser facts and the three lifts are stated at the census sources (`StabFixSrc`,
`Lift41Src`, `Lift37Src`, `Lift43Src`), and Stage 2's `StabFix`, `Lift41`, `Lift37N`, `Lift43N` for the
orbits are derived.

Since Stage 2's `FIInputs7` and `RelInputs` require the unrestricted fields, `LocalInputs9` is
converted directly to Stage 2's `LocalInputs4` (`LocalInputs9.toLocalInputs4`), proving its fields
`prop_cusps_fi`, `prop_53`, `nonordinary_Y`, `prop_37_rest`, `prop_43_rest`; Stage 1's
`local_exclusion` then applies through `LocalInputs4.toLocalInputs3`, `toLocalInputs2`
(`LocalInputs9.local_exclusion`). `Inputs9` is the endpoint of the same shape as `Inputs8`, and
`Inputs9.main9` the fourteen equalities, proved as `Stage2.main` (Stage 1's `global`, Stage 2's
`claimed_subset_S`).
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.Hecke Paper57.Stage2.FI Paper57.Stage2.Rel

/-- The inputs of Sections 5 and 6 over the models of the core `C`, with the review fixes of the
formal-immersion and relative inputs. The fields up to `lift41` are those of `LocalInputs8` (same
categories); `rel` and `fi` are the restricted `RelInputs9`, `FIInputs9`; `p37` as in
`LocalInputs8`. -/
structure LocalInputs9 (C : Core3) : Type 1 where
  /-- Hecke operators and principal divisors on `X₁(p)_{𝔽₂}` -/
  H : HeckeF2 C.F
  /-- (E) `prop:gonality` b) (`[DvH, Table 1]`): `gon_ℚ X₁(37) = 18`. (These three (E) statements
  about `X₁(p)` in characteristic `0` would belong with the core's `gon` facts rather than with the
  (F) records of `LocalInputs9`; review A, should-fix 4, cosmetic, not moved.) -/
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
  /-- (M/F) the census at `61` (`ss15_fixed` is derived from `frob2`, `A_dia` from `equiv`,
  `o20_orbit` holds by definition of `excOf`) -/
  census61 : Census61Src C.F rep61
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
  /-- (M/F) the census at `41` (`ss5_sq` from `frob2`, `deg_dia`/`A_dia` from `equiv`, `o14_orbit`
  by definition of `excOf`) -/
  census41 : Census41Src C.F rep41
  /-- (F) the records of the sieve at `41` -/
  records41 : Records41 C.F H rep41
  /-- the closed point of each census source at `43` -/
  rep43 : ℕ → C.F.Pt 43
  /-- (M/F) the census at `43` (`cube_fixed` from `frob2`, `deg_dia`/`A_dia` from `equiv`, the
  orbit fields by definition of `excOf`) -/
  census43 : Census43Src C.F rep43
  /-- (F) the records of the sieve at `43` -/
  records43 : Records43 C.F H rep43
  /-- the closed point of each census source at `113` -/
  rep113 : ℕ → C.F.Pt 113
  /-- (M/F) the census at `113` (`frob2` is `frob2`, `deg_dia`/`A_dia` from `equiv`, `exc_fix` from
  `fix.o8`, `o8_orbit` by definition of `excOf`) -/
  census113 : Census113Src C.F rep113
  /-- (F) the records of the sieve at `113` -/
  records113 : Records113 C.F H rep113
  /-- the closed point of each census source at `37` -/
  rep37 : ℕ → C.F.Pt 37
  /-- (M/F) the census at `37` (`deg_dia` from `equiv`, the orbit fields by definition of
  `excOf`) -/
  census37 : Census37Src C.F rep37
  /-- (F) + (M) the records of the sieve at `37` -/
  records37 : Records37 C.F H rep37
  /-- (F) the stabiliser facts of Table 7 at the census sources (`StabFixSrc`; Stage 2's `StabFix`
  for the orbits `excOf` is derived, `StabFixSrc.toStabFix`) -/
  fix : StabFixSrc C.F rep37 rep43 rep61 rep113
  /-- Abstract data (track A3): the Hecke correspondences `T_q` for odd `q` (over `ℚ`, on the
  core's `Pic p`, and over `𝔽₂`). -/
  heckeT : HeckeOps C.P C.F
  /-- (E, M) track A3: the new facts of `lem:hecke` (`HeckeNew`), on the core's models. -/
  heckeNew : HeckeNewCore C.R H C.P C.RC C.RP heckeT
  /-- (F) + (M) the explicit point behind `O₁₄` at `41` (`Lift41Src`: its reduction is source `79`;
  Stage 2's `Lift41` for the orbit is derived, `Lift41Src.toLift`) -/
  lift41 : Lift41Src C.X C.F C.R rep41
  /-- (F) + (M) the explicit point behind the second `O₁₀` at `37` (`Lift37Src`: its reduction is
  source `12`, `audit11/stabilizers.log:12`) -/
  lift37 : Lift37Src C.X C.F C.R rep37
  /-- (F) + (M) the explicit point behind `O₁₄` at `43` (`Lift43Src`: its reduction is source `91`,
  `degree16/lift43_14.log` line 2) -/
  lift43 : Lift43Src C.X C.F C.R rep43
  /-- (E/O, M, F, O) A5's relative inputs with `lem:relD` only at `(53, key53, 21, 1)` and no record
  at `61` (`RelInputs9`), over `Core3.stab`. -/
  rel : RelInputs9 C.X C.F C.R (C.stab gon_37 gon_41 gon_43 fdia frob2)
  /-- (E/O, O, E, E+F, F, F+M, M) the formal-immersion inputs restricted to the keys used, with the
  record and premise at `(22, 61)` (`FIInputs9`). -/
  fi : FIInputs9 C.X C.F C.R (excOf C.F rep37 rep41 rep43 rep61 rep113) rel.orb53
  /-- (data, (E) `[MSD, Section 5]`, (F)+(M)) track A5's `P37Inputs` over `Core3.stab`. -/
  p37 : P37Inputs C.X C.F C.R (C.stab gon_37 gon_41 gon_43 fdia frob2)

namespace LocalInputs9

variable {C : Core3}

/-- The `lem:stab` inputs of `I` (Stage 2's `StabInputs.ofBase` of the core). -/
def stab (I : LocalInputs9 C) : StabInputs C.X C.F C.R :=
  C.stab I.gon_37 I.gon_41 I.gon_43 I.fdia I.frob2

/-- The exceptional sets of Table 7: the orbits of the census sources (`excOf`). -/
def exc (I : LocalInputs9 C) : ExcSets C.F := excOf C.F I.rep37 I.rep41 I.rep43 I.rep61 I.rep113

/-- Stage 2's `StabFix` for the orbits. -/
theorem stabFix (I : LocalInputs9 C) : StabFix C.F I.exc I.rep113 :=
  I.fix.toStabFix I.fdia I.equiv I.census37 I.census43

/-- **Stage 2's `LocalInputs4` from `LocalInputs9`**: `X`, `hX`, `F`, `R`, `hR` are the core's, `stab`
is `Core3.stab`, the five census fields are derived from `frob2` and `fdia`; `prop_cusps_fi`
(`propCuspsFI_at`, with `cusps61_22_fi` at `(22, 61)`), `prop_53` (`prop_53_at`, with
`noOrbitFI53_at`), `nonordinary_Y` (A5's `nonordinary_Y_of`), `prop_37_rest` (A5's
`prop_37_nonic_of`, `prop37Rest2_at`) and `prop_43_rest` (`prop43Rest_at`) are proved. -/
def toLocalInputs4 (I : LocalInputs9 C) : LocalInputs4 where
  X := C.X
  F := C.F
  R := C.R
  H := I.H
  E := I.exc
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
  census61 := (Census61Src.toCore I.census61).toLink I.equiv I.fdia I.frob2
  records61 := I.records61
  rep97 := I.rep97
  census97 := I.census97
  records97 := I.records97
  rep41 := I.rep41
  census41 := (Census41Src.toCore I.census41).toLink I.equiv I.fdia I.frob2
  records41 := I.records41
  rep43 := I.rep43
  census43 := (Census43Src.toCore I.census43).toLink I.equiv I.fdia I.frob2
  records43 := I.records43
  rep113 := I.rep113
  census113 := (Census113Src.toCore I.census113).toLink I.equiv I.fdia I.frob2 I.stabFix.o8
  records113 := I.records113
  rep37 := I.rep37
  census37 := (Census37Src.toCore I.census37).toLink I.equiv
  records37 := I.records37
  stab := I.stab
  fix := I.stabFix
  heckeT := I.heckeT
  heckeNew := I.heckeNew.toHeckeNew I.equiv
  prop_cusps_fi := propCuspsFI_at I.stab I.exc C.link C.hR I.fi.FD
    (fun _ hr => I.fi.link _ (cusp_mem_fiKeys hr)) (fun _ hr => I.fi.fib _ (cusp_mem_fiKeys hr))
    (fun _ hr => I.fi.mono _ (cusp_mem_monoKeys hr)) I.fi.premise_cusps I.fi.cusps
    (cusps61_22_fi I.stab I.exc C.link C.hR I.fi.FD (I.fi.link _ key61_mem_fiKeys)
      (I.fi.fib _ key61_mem_fiKeys) I.fi.premise61 I.fi.fi61)
  lift41 := I.lift41.toLift C.hR (C.ratCusp 41 (by norm_num) (by norm_num)) I.equiv I.census41
  prop_53 := prop_53_at I.stab I.exc C.link C.hR I.rel.link I.rel.relD I.rel.rec53
    (noOrbitFI53_at I.stab C.link C.hR I.fi.FD (I.fi.link _ key53_mem_fiKeys)
      (I.fi.fib _ key53_mem_fiKeys) (I.fi.mono _ key53_mem_monoKeys) I.fi.premise53 I.fi.fi53)
  nonordinary_Y := nonordinary_Y_of I.stab I.exc C.link C.hR
    (Quot2Link.toQuotLink I.stab.quot I.rel.link2) (fun _ => rfl) I.rel.lemY
  prop_37_rest := ⟨prop_37_nonic_of I.stab C.link I.p37,
    prop37Rest2_at I.stab I.exc C.link C.hR I.fi.FD (I.fi.link _ key37_mem_fiKeys)
      (I.fi.fib _ key37_mem_fiKeys) I.fi.premise37 I.fi.fi37
      (I.lift37.toN C.hR I.equiv I.census37)⟩
  prop_43_rest := prop43Rest_at I.stab I.exc C.link C.hR I.fi.FD (I.fi.link _ key43_mem_fiKeys)
    (I.fi.fib _ key43_mem_fiKeys) I.fi.premise43 I.fi.fi43
    (I.lift43.toN C.hR I.equiv I.census43)

/-- The models of `toLocalInputs4` are the core's. -/
theorem toLocalInputs4_models (I : LocalInputs9 C) :
    I.toLocalInputs4.X = C.X ∧ I.toLocalInputs4.hX = C.link ∧ I.toLocalInputs4.F = C.F ∧
      I.toLocalInputs4.R = C.R ∧ I.toLocalInputs4.stab.P = C.P ∧ I.toLocalInputs4.stab.G = C.G ∧
      I.toLocalInputs4.stab.Q = C.Q ∧ I.toLocalInputs4.stab.RC = C.RC ∧
      I.toLocalInputs4.stab.RP = C.RP ∧ I.toLocalInputs4.stab.gon = C.gon :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The local exclusion (Sections 5 and 6) from `LocalInputs9`. -/
theorem local_exclusion (I : LocalInputs9 C) {d p : ℕ} (h : IsLocal d p) : p ∉ S d :=
  Sieve.local_exclusion2 I.toLocalInputs4.toLocalInputs3.toLocalInputs2 h

end LocalInputs9

/-! ## The endpoint -/

/-- The inputs of Theorem 1.1 with one set of models and the review fixes: the core `Core3`, the
rest of `prop:large` (`LargeInputs3`, unchanged), and `LocalInputs9` over the core. -/
structure Inputs9 : Type 1 where
  /-- Section 4 apart from `prop:large`, with the shared models (tracks C, A) -/
  core : Core3
  /-- the remaining inputs of `prop:large` (tracks C, C2), unchanged -/
  large : Bound.LargeInputs3 core.toGlobalCore2
  /-- Sections 5 and 6 over the core's models, with the review fixes -/
  loc : LocalInputs9 core

namespace Inputs9

/-- Stage 1's `GlobalInputs` (Section 4, `prop:large` by `prop_large`). -/
noncomputable def global (I : Inputs9) : GlobalInputs :=
  I.large.toLargeInputs2.toLargeInputs.toGlobalInputs

/-- Theorem 1.1, membership form, from `Inputs9`. -/
theorem mem_S_iff (I : Inputs9) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) (p : ℕ) :
    p ∈ S d ↔ p ∈ claimed d := by
  constructor
  · intro hp
    rcases Paper57.global I.global h9 h22 hp with h | h
    · exact h
    · exact absurd hp (I.loc.local_exclusion h)
  · intro hp
    exact Stage2.claimed_subset_S h9 h22 hp

/-- Theorem 1.1 (`thm:main`), as printed, from `Inputs9`. -/
theorem main9 (I : Inputs9) :
    S 9 = P 31 ∧ S 11 = P 31 ∧
    S 10 = P 37 ∧ S 13 = P 37 ∧ S 16 = P 37 ∧
    S 12 = P 37 ∪ {43} ∧ S 15 = P 37 ∪ {43} ∧
    S 14 = P 43 ∧ S 17 = P 43 ∧ S 18 = P 43 ∧ S 19 = P 43 ∧
    S 20 = P 47 ∪ {61} ∧
    S 21 = P 47 ∧
    S 22 = P 53 ∪ {67} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Set.ext (mem_S_iff I (by norm_num) (by norm_num))

end Inputs9

end Paper57.Stage3.Unify
