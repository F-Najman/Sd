import Paper57.Stage3.Unify.FIParams

/-!
# Paper 57, Stage 3, track A: the exceptional sets of Table 7 as orbits of census sources

In Stage 2 the exceptional ordinary closed points of Table 7 (`ExcSets`: `O₆`, `O₉`, `O₁₀`, `O₁₀'` at
`37`, `O₁₄` at `41`, `O₁₂`, `O₁₄`, `O₁₅` at `43`, `O₂₀` at `61`, `O₈` at `113`) were ten abstract sets,
bounded from below by the census fields `o*_orbit` ("the `Δ(p)`-orbit of source `i` lies in the set")
and from above by the stabiliser facts `StabFix` and the lifts `Lift41`, `Lift37`, `Lift43` ("every
point of the set is fixed by `h`, has degree `n`, is a reduction"); reviews A2 (W3, W4) and A4 (W2)
noted that these inputs are true only when the sets are exactly the orbits.

Here the sets are **defined** as the `Δ(p)`-orbits of the archive's census sources (`excOf`), as in
the paper (Table 7 lists orbits), so that

* the ten census fields `o6_orbit`, `o9_orbit`, `o10a_orbit`, `o10b_orbit` (37), `o14_orbit` (41),
  `o12_orbit`, `o14_orbit`, `o15_orbit` (43), `o20_orbit` (61), `o8_orbit` (113) hold by definition
  (`Census37Src.toCore`, ...: the narrower census structures `Census{37,41,43,61,113}Src` drop them);
* the stabiliser facts become statements about the sources themselves (`StabFixSrc`: `⟨h⟩` fixes the
  closed point of the source, which is what `audit11/stabilizers.m`, `degree16/stabilizers.m` check);
  the facts for the whole orbit follow because `Δ(p)` is abelian (`F2DiaLink`), and the degrees from
  the census degrees (`rep_deg`, checked by `decide` on the census blocks) and `F2Equiv.deg_dia`
  (`StabFixSrc.toStabFix`);
* the lifts become statements about one source (`Lift41Src`, `Lift37Src`, `Lift43Src`: the
  reduction of the explicit point of Section 3 is the closed point of source `79`, `12`, resp. `91`);
  the other points of the orbit are the reductions of the diamond translates (`RedLink.red_dia`,
  `RatCuspLink.dia_noncusp`).
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage2.FI

/-- The `Δ(p)`-orbit of a closed point of `X₁(p)_{𝔽₂}`. -/
def orbitOf (F : F2Model) {p : ℕ} (y : F.Pt p) : Set (F.Pt p) :=
  {z | ∃ a, Nat.Coprime a p ∧ z = F.dia a y}

/-- **The exceptional sets of Table 7**, defined as orbits of census sources (`audit11/sources37.m`:
`1` = `O₆`, `5` = `O₉`, `13` = `O₁₀` fixed by `⟨6⟩`, `12` = `O₁₀` of the explicit point;
`degree15/sources41.m`: `79` = `O₁₄`; `degree16/sources43.m`: `29` = `O₁₂`, `91` = `O₁₄`, `207`, `221`
= `O₁₅`; `degree21/sources61.m`: `2921` = `O₂₀`; `degree16/sources113.m`: `2` = `O₈`; the source
numbers of Stage 2's census fields `o*_orbit`). -/
def excOf (F : F2Model) (rep37 : ℕ → F.Pt 37) (rep41 : ℕ → F.Pt 41) (rep43 : ℕ → F.Pt 43)
    (rep61 : ℕ → F.Pt 61) (rep113 : ℕ → F.Pt 113) : ExcSets F where
  O6_37 := orbitOf F (rep37 1)
  O9_37 := orbitOf F (rep37 5)
  O10a_37 := orbitOf F (rep37 13)
  O10b_37 := orbitOf F (rep37 12)
  O14_41 := orbitOf F (rep41 79)
  O12_43 := orbitOf F (rep43 29)
  O14_43 := orbitOf F (rep43 91)
  O15_43 := orbitOf F (rep43 207) ∪ orbitOf F (rep43 221)
  O20_61 := orbitOf F (rep61 Level61.o20Src)
  O8_113 := orbitOf F (rep113 2)

theorem mem_orbitOf {F : F2Model} {p : ℕ} (y : F.Pt p) {a : ℕ} (ha : Nat.Coprime a p) :
    F.dia a y ∈ orbitOf F y := ⟨a, ha, rfl⟩

/-! ## Census structures without the orbit fields -/

/-- `Census37Core` without the orbit fields (true by definition of `excOf`). -/
structure Census37Src (F : F2Model) (rep : ℕ → F.Pt 37) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level37.nSrc → F.deg (rep i) = srcDeg Level37.blocks i
  /-- (M/F) ordinary census in degree `≤ 11` -/
  complete_ord : ∀ y : F.Pt 37, F.kind y = FKind.ordinary → F.deg y ≤ 11 →
    IsCensusPt37 rep y ∧ F.deg y ∈ Level37.ordDegs
  /-- (M/F) Table 5 at `37` in degree `≤ 11` (only `SS₉`) -/
  complete_non : ∀ y : F.Pt 37, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 11 → (toKind (F.kind y), F.deg y) ∈ table5Types 37

/-- `Census41Core` without the orbit field. -/
structure Census41Src (F : F2Model) (rep : ℕ → F.Pt 41) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level41.nSrc → F.deg (rep i) = srcDeg Level41.blocks i
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt41 rep y ∧ F.deg y ∈ Level41.ordDegs
  /-- (M/F) Table 5 at `41` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 41, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 41

/-- `Census43Core` without the orbit fields. -/
structure Census43Src (F : F2Model) (rep : ℕ → F.Pt 43) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level43.nSrc → F.deg (rep i) = srcDeg Level43.blocks i
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt43 rep y ∧ F.deg y ∈ Level43.ordDegs
  /-- (M/F) Table 5 at `43` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 43, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 43

/-- `Census61Core` without the orbit field. There is no `rep_deg` field at `61`: the degree of the
census source of `O₂₀` (source `2921`, degree `20`) is recorded in `StabFixSrc.o20_61` (review A,
should-fix 6). -/
structure Census61Src (F : F2Model) (rep : ℕ → F.Pt 61) : Prop where
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 61, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt61 rep y ∧ F.deg y ∈ Level61.ordDegs
  /-- (M/F) Table 5 at `61` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 61, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 61

/-- `Census113Core` without the orbit field. -/
structure Census113Src (F : F2Model) (rep : ℕ → F.Pt 113) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level113.nSrc → F.deg (rep i) = srcDeg Level113.blocks i
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 113, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt113 rep y ∧ F.deg y ∈ Level113.ordDegs
  /-- (M/F) Table 5 at `113` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 113, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 113

section ToCore

variable {F : F2Model} {rep37 : ℕ → F.Pt 37} {rep41 : ℕ → F.Pt 41} {rep43 : ℕ → F.Pt 43}
  {rep61 : ℕ → F.Pt 61} {rep113 : ℕ → F.Pt 113}

theorem Census37Src.toCore (c : Census37Src F rep37) :
    Census37Core F (excOf F rep37 rep41 rep43 rep61 rep113) rep37 :=
  ⟨c.rep_deg, c.complete_ord, c.complete_non, fun _ ha => mem_orbitOf _ ha,
    fun _ ha => mem_orbitOf _ ha, fun _ ha => mem_orbitOf _ ha, fun _ ha => mem_orbitOf _ ha⟩

theorem Census41Src.toCore {H : HeckeF2 F} (c : Census41Src F rep41) :
    Census41Core F H (excOf F rep37 rep41 rep43 rep61 rep113) rep41 :=
  ⟨c.rep_deg, c.complete_ord, c.complete_non, fun _ ha => mem_orbitOf _ ha⟩

theorem Census43Src.toCore {H : HeckeF2 F} (c : Census43Src F rep43) :
    Census43Core F H (excOf F rep37 rep41 rep43 rep61 rep113) rep43 :=
  ⟨c.rep_deg, c.complete_ord, c.complete_non, fun _ ha => mem_orbitOf _ ha,
    fun _ ha => mem_orbitOf _ ha, fun _ ha => ⟨Or.inl (mem_orbitOf _ ha), Or.inr (mem_orbitOf _ ha)⟩⟩

theorem Census61Src.toCore {H : HeckeF2 F} (c : Census61Src F rep61) :
    Census61Core F H (excOf F rep37 rep41 rep43 rep61 rep113) rep61 :=
  ⟨c.complete_ord, c.complete_non, fun _ ha => mem_orbitOf _ ha⟩

theorem Census113Src.toCore {H : HeckeF2 F} (c : Census113Src F rep113) :
    Census113Core F H (excOf F rep37 rep41 rep43 rep61 rep113) rep113 :=
  ⟨c.rep_deg, c.complete_ord, c.complete_non, fun _ ha => mem_orbitOf _ ha⟩

end ToCore

/-! ## The stabiliser facts at the sources -/

/-- (F) The stabiliser facts of Table 7, at the census sources (the paper: "All the statements that
`h` fixes a closed point of `X₁(p)_{𝔽₂}`, apart from those that follow from `lem:frob2`, are checked on
the elliptic curves representing these points"). Each is a statement about one closed point, which
is what the archive checks (the scripts select the source by its degree and orbit length, which
identify it in the census; review A2 W5): `audit11/stabilizers.log:5–8` (`37`: degree `6` orbit `3`
= source `1` fixed by `⟨8⟩`, degree `9` orbit `2` = source `5` by `⟨4⟩`, degree `10` orbit `9` =
source `13` by `⟨6⟩`), `degree16/stabilizers.log:8–9` (`43`: degree `12` orbit `7` = source `29`,
degree `15` orbit `7` = sources `207`, `221`, `representatives=2`, by `⟨37⟩`), `degree21/relative61_o20_independent.json` (`61`: source `2921`, ordinary degree `20`, closed
orbit `6`, so its stabiliser has order `5`, i.e. is `⟨3⟩`; review A2 S4 recomputed it),
`degree16/stabilizers.log:20–22` and `degree19/stabilizers.log:18–20` (`113`: source `2` by `⟨40⟩`;
source `3`: `degree=8 orbit=28 diamond=98`, `98 ≡ -128`, so `⟨128⟩`; review A2 S5). -/
structure StabFixSrc (F : F2Model) (rep37 : ℕ → F.Pt 37) (rep43 : ℕ → F.Pt 43)
    (rep61 : ℕ → F.Pt 61) (rep113 : ℕ → F.Pt 113) : Prop where
  /-- (F) source `1` at `37` (`O₆`) is fixed by `⟨8⟩` -/
  o6 : F.dia 8 (rep37 1) = rep37 1
  /-- (F) source `5` at `37` (`O₉`) is fixed by `⟨4⟩` -/
  o9 : F.dia 4 (rep37 5) = rep37 5
  /-- (F) source `13` at `37` (the first `O₁₀`) is fixed by `⟨6⟩` -/
  o10a : F.dia 6 (rep37 13) = rep37 13
  /-- (F) source `29` at `43` (`O₁₂`) is fixed by `⟨37⟩` -/
  o12_43 : F.dia 37 (rep43 29) = rep43 29
  /-- (F) sources `207`, `221` at `43` (`O₁₅`) are fixed by `⟨37⟩` -/
  o15_43 : F.dia 37 (rep43 207) = rep43 207 ∧ F.dia 37 (rep43 221) = rep43 221
  /-- (F) source `2921` at `61` (`O₂₀`) is fixed by `⟨3⟩` and has degree `20` -/
  o20_61 : F.dia 3 (rep61 Level61.o20Src) = rep61 Level61.o20Src ∧
    F.deg (rep61 Level61.o20Src) = 20
  /-- (F) source `2` at `113` (the exceptional `O₈`) is fixed by `⟨40⟩` -/
  o8 : F.dia 40 (rep113 2) = rep113 2
  /-- (F) source `3` at `113` (the generic `O₈`, orbit `28`) is fixed by `⟨128⟩` -/
  gen8 : F.dia 128 (rep113 3) = rep113 3

/-- (finite, kernel) The census degrees of the sources of Table 7. -/
theorem src_degs :
    srcDeg Level37.blocks 1 = 6 ∧ srcDeg Level37.blocks 5 = 9 ∧ srcDeg Level37.blocks 13 = 10 ∧
    srcDeg Level37.blocks 12 = 10 ∧ 13 ≤ Level37.nSrc ∧
    srcDeg Level41.blocks 79 = 14 ∧ 79 ≤ Level41.nSrc ∧
    srcDeg Level43.blocks 29 = 12 ∧ srcDeg Level43.blocks 91 = 14 ∧
    srcDeg Level43.blocks 207 = 15 ∧ srcDeg Level43.blocks 221 = 15 ∧ 221 ≤ Level43.nSrc := by
  decide

section Fix

variable {F : F2Model}

/-- `⟨h⟩` fixes every point of the orbit of a point fixed by `⟨h⟩` (`Δ(p)` is abelian). -/
theorem fix_orbit (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {h : ℕ} (hh : ¬ p ∣ h)
    {y : F.Pt p} (hy : F.dia h y = y) : ∀ z ∈ orbitOf F y, F.dia h z = z := by
  rintro z ⟨a, ha, rfl⟩
  have ha' := coprime_not_dvd hp ha
  rw [← hF.dia_mul hp h5 h a y hh ha', mul_comm, hF.dia_mul hp h5 a h y ha' hh, hy]

/-- The points of the orbit of `y` have the degree of `y`. -/
theorem deg_orbit {H : HeckeF2 F} (eqv : F2Equiv F H) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {y : F.Pt p} : ∀ z ∈ orbitOf F y, F.deg z = F.deg y := by
  rintro z ⟨a, ha, rfl⟩
  exact eqv.deg_dia hp h5 a (coprime_not_dvd hp ha) y

/-- Stage 2's `StabFix` for `excOf`, from the source-level facts, `F2DiaLink`, `F2Equiv` and the
census degrees. -/
theorem StabFixSrc.toStabFix {H : HeckeF2 F} {rep37 : ℕ → F.Pt 37} {rep41 : ℕ → F.Pt 41}
    {rep43 : ℕ → F.Pt 43} {rep61 : ℕ → F.Pt 61} {rep113 : ℕ → F.Pt 113}
    (s : StabFixSrc F rep37 rep43 rep61 rep113) (hF : F2DiaLink F) (eqv : F2Equiv F H)
    (c37 : Census37Src F rep37) (c43 : Census43Src F rep43) :
    StabFix F (excOf F rep37 rep41 rep43 rep61 rep113) rep113 := by
  have p37 : (37 : ℕ).Prime := by norm_num
  have p43 : (43 : ℕ).Prime := by norm_num
  have p61 : (61 : ℕ).Prime := by norm_num
  have p113 : (113 : ℕ).Prime := by norm_num
  obtain ⟨d1, d5, d13, -, n37, -, -, d29, d91, d207, d221, n43⟩ := src_degs
  have r37 := fun i (h1 : 1 ≤ i) (h2 : i ≤ Level37.nSrc) => c37.rep_deg i h1 h2
  have r43 := fun i (h1 : 1 ≤ i) (h2 : i ≤ Level43.nSrc) => c43.rep_deg i h1 h2
  refine ⟨fun y hy => ⟨fix_orbit hF p37 (by norm_num) (by norm_num) s.o6 y hy, ?_⟩,
    fun y hy => ⟨fix_orbit hF p37 (by norm_num) (by norm_num) s.o9 y hy, ?_⟩,
    fun y hy => ⟨fix_orbit hF p37 (by norm_num) (by norm_num) s.o10a y hy, ?_⟩,
    fun y hy => ⟨fix_orbit hF p43 (by norm_num) (by norm_num) s.o12_43 y hy, ?_⟩,
    fun y hy => ?_,
    fun y hy => ?_,
    fun y hy => ⟨fix_orbit hF p61 (by norm_num) (by norm_num) s.o20_61.1 y hy, ?_⟩,
    fun y hy => fix_orbit hF p113 (by norm_num) (by norm_num) s.o8 y hy,
    s.gen8⟩
  · rw [deg_orbit eqv p37 (by norm_num) y hy, r37 1 (by norm_num) (by omega), d1]
  · rw [deg_orbit eqv p37 (by norm_num) y hy, r37 5 (by norm_num) (by omega), d5]
  · rw [deg_orbit eqv p37 (by norm_num) y hy, r37 13 (by norm_num) (by omega), d13]
  · rw [deg_orbit eqv p43 (by norm_num) y hy, r43 29 (by norm_num) (by omega), d29]
  · rw [deg_orbit eqv p43 (by norm_num) y hy, r43 91 (by norm_num) (by omega), d91]
  · rcases hy with hy | hy
    · exact ⟨fix_orbit hF p43 (by norm_num) (by norm_num) s.o15_43.1 y hy,
        by rw [deg_orbit eqv p43 (by norm_num) y hy, r43 207 (by norm_num) (by omega), d207]⟩
    · exact ⟨fix_orbit hF p43 (by norm_num) (by norm_num) s.o15_43.2 y hy,
        by rw [deg_orbit eqv p43 (by norm_num) y hy, r43 221 (by norm_num) (by omega), d221]⟩
  · rw [deg_orbit eqv p61 (by norm_num) y hy, s.o20_61.2]

end Fix

/-! ## The lifts at the sources -/

section Lifts

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (F) + (M) `prop:41`: the reduction of the closed point of degree `14` of the explicit point of
order `41` of Section 3 is the closed point of source `79` (`degree15/known41_lifting.m` line 4 takes
source `79`, line 15 asserts that a multiple of the explicit point reduces to its Tate coordinates;
log `degree15/known41_lifting.log` line 3, `S15_KNOWN41_DIRECT_TATE_REDUCTION_MATCH_VERIFIED`;
`degree15/lift41_charzero.log`, `S15_KNOWN41_CHARACTERISTIC_ZERO_LIFT_VERIFIED`; (M): its reduction
is the single closed point `{rep41 79}`). The conjunct `¬ X.IsCusp s` is part of the input here,
while `Lift37Src`, `Lift43Src` derive it (review A, should-fix 7); it is true (the script asserts
that the discriminant is non-zero) and probably derivable in the same way, which would change the
type of this definition and was not done. -/
def Lift41Src (X : X1Model) (F : F2Model) (R : RedModel X F) (rep41 : ℕ → F.Pt 41) : Prop :=
  ∃ s : X.Cl 41, ¬ X.IsCusp s ∧ R.red s = {rep41 79}

/-- (F) + (M) `prop:37`: the reduction of the closed point of degree `10` of the explicit point of
order `37` of Section 3 is the closed point of source `12` (`audit11/stabilizers.log:12`,
`AUDIT37_DECIC_WITNESS_MATCH source=12 verified=true`; `audit11/decic_witness.log:1`, from
`audit11/verify37_witness.m`; review A4 S2). -/
def Lift37Src (X : X1Model) (F : F2Model) (R : RedModel X F) (rep37 : ℕ → F.Pt 37) : Prop :=
  ∃ s : X.Cl 37, R.red s = {rep37 12}

/-- (F) + (M) `prop:43`: the reduction of the closed point of degree `14` of the explicit point of
order `43` (van Hoeij's tables) is the closed point of source `91` (`degree16/lift43_14.m` line 2 takes
`AuditSources[91]`; log `degree16/lift43_14.log` line 2, `S16_KNOWN43_DEGREE14_LIFT_MATCH_COMPLETE`). -/
def Lift43Src (X : X1Model) (F : F2Model) (R : RedModel X F) (rep43 : ℕ → F.Pt 43) : Prop :=
  ∃ s : X.Cl 43, R.red s = {rep43 91}

variable {rep37 : ℕ → F.Pt 37} {rep41 : ℕ → F.Pt 41} {rep43 : ℕ → F.Pt 43}
  {rep61 : ℕ → F.Pt 61} {rep113 : ℕ → F.Pt 113}

/-- Stage 2's `Lift41` for `excOf` from `Lift41Src`. -/
theorem Lift41Src.toLift {H : HeckeF2 F} {RC : RatCusps X} (l : Lift41Src X F R rep41)
    (hR : RedLink R) (hRC : RatCuspLink RC R 41) (eqv : F2Equiv F H) (c41 : Census41Src F rep41) :
    Lift41 X F R (excOf F rep37 rep41 rep43 rep61 rep113) := by
  have hp : (41 : ℕ).Prime := by norm_num
  obtain ⟨-, -, -, -, -, d79, n41, -⟩ := src_degs
  obtain ⟨s, hnc, hs⟩ := l
  intro y hy
  refine ⟨by rw [deg_orbit eqv hp (by norm_num) y hy, c41.rep_deg 79 (by norm_num) n41, d79], ?_⟩
  obtain ⟨a, ha, rfl⟩ := hy
  have hnd := coprime_not_dvd hp ha
  exact ⟨X.dia a s, hRC.dia_noncusp a s hnd hnc,
    by rw [(RedLink.toAt hR 41).red_dia a s hnd, hs, Multiset.map_singleton]⟩

/-- `Lift37N` for `excOf` from `Lift37Src`. -/
theorem Lift37Src.toN {H : HeckeF2 F} (l : Lift37Src X F R rep37) (hR : RedLink R)
    (eqv : F2Equiv F H) (c37 : Census37Src F rep37) :
    Lift37N X F R (excOf F rep37 rep41 rep43 rep61 rep113) := by
  have hp : (37 : ℕ).Prime := by norm_num
  obtain ⟨-, -, -, d12, n37, -⟩ := src_degs
  obtain ⟨s, hs⟩ := l
  intro y hy
  refine ⟨by rw [deg_orbit eqv hp (by norm_num) y hy, c37.rep_deg 12 (by norm_num) (by omega), d12],
    ?_⟩
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨X.dia a s, by
    rw [(RedLink.toAt hR 37).red_dia a s (coprime_not_dvd hp ha), hs, Multiset.map_singleton]⟩

/-- `Lift43N` for `excOf` from `Lift43Src`. -/
theorem Lift43Src.toN {H : HeckeF2 F} (l : Lift43Src X F R rep43) (hR : RedLink R)
    (eqv : F2Equiv F H) (c43 : Census43Src F rep43) :
    Lift43N X F R (excOf F rep37 rep41 rep43 rep61 rep113) := by
  have hp : (43 : ℕ).Prime := by norm_num
  obtain ⟨-, -, -, -, -, -, -, -, d91, -, -, n43⟩ := src_degs
  obtain ⟨s, hs⟩ := l
  intro y hy
  refine ⟨by rw [deg_orbit eqv hp (by norm_num) y hy, c43.rep_deg 91 (by norm_num) (by omega), d91],
    ?_⟩
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨X.dia a s, by
    rw [(RedLink.toAt hR 43).red_dia a s (coprime_not_dvd hp ha), hs, Multiset.map_singleton]⟩

end Lifts

end Paper57.Stage3.Unify
