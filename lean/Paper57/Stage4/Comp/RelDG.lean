import Paper57.Stage3.Final2.RelDH

/-!
# Paper 57, Stage 4, track M: `lem:relD` at `53` with guarded fields, and `fF_zero` from narrower inputs

**Guarded fields.** `Final2.RelDH.RelD53InputsH` has three (M) fields without the guard `RankCond` (inherited
from track D; Stage 3 review of track H, should-fix 1): `onL_iff`, `expand_w`, `mw_red`. They describe the formal
coordinates `v_j` at `x̄` cutting out `L` and the expansion `f^*w_l = Σ_j m_{lj} v_j`, which the paper only has
where the rank condition holds (`x̄ ∈ L_k`, `L` smooth at `x̄`). `RelD53InputsG` states them with the guard;
`RelD53InputsH.toG` shows it is **formally weaker**, and `relD53_ofG` proves the consumer `RelD53` (exactly the
type of `RelInputs9.relD`, as `RelDH.relD53_ofH`) from it: the only consumer of the three fields (track D's
`relative_of`, reached through `RelDH.toRelD53Inputs`) uses them under `RankCond`.

**`fF_zero`** ((E)+(M), with the (O) remark after `lem:relD`; manuscript the manuscript source at `b887569`,
`02_notation.tex` lines 178–179): "`f` vanishes at
`x̄`". `FFZeroInputs` states what the paper's argument uses, and `fF_zero_of` proves the remark:

* (M) `rank_onL`: the rank condition presupposes `x̄ ∈ L_k = R̄ + π^*Y_k^{(1)}` (`x̄ = R̄ + π^*y`, `y ∈ Y(𝔽₂)`, `x̄` of
  degree `21`) — the meaning of the abstract `RD.RankCond` (as for `RelD53InputsH.rank_ker`);
* (M) `fF_def`: `f_{𝔽₂}(Z) = t[Z - 21c̄₀]` on effective divisors of degree `21` (with `t` extended to `Pic` by
  `t(c̄₀) = 0`, `deg c̄₀ = 1`);
* (M) `t_ker`: `t = ι ∘ A₃ ∘ (⟨10⟩ - 1)` (`t = (⟨10⟩ - 1)A₃`, `lem:relD` at `53`), so `t` kills every class `c`
  with `A₃(⟨10⟩c - c) = 0`;
* (M) `dia_cls`, `pull_inv`: `⟨10⟩` acts on classes through closed points, and `π^*y` is `⟨10⟩`-invariant
  (`π ∘ ⟨10⟩ = π`, `Y = X₁(53)/⟨10⟩`) — this is "`t` kills `π^*J_Y`";
* (E)+(M) `A3_cusp`: `A₃` kills the class of the reduction of every rational cusp (`lem:torsion` c), `A_q c = 0` as
  divisors for a rational cusp `c`, reduced modulo `2`; `02_notation.tex:68`);
* `c0`, `c0_lift`: `c̄₀` is the reduction of a rational cusp; and the endpoint's `RatCuspLink RC R 53`,
  `RedLinkAt R 53` (`⟨10⟩` permutes the rational cusps and commutes with reduction).

The paper's computation `t[R + π^*E₀ - 21c₀] = A₃[(⟨10⟩ - 1)R - 21(⟨10⟩ - 1)c₀] = 0` is then proved in Lean.
Not formally weaker than `fF_zero` (new data `PicF`, `tF`, `A3F`, `dia10F`, `YF`, `pullF`); what is gained: the
(O) remark is proved, and the inputs are definitions of `f`, `t`, `π^*` over `𝔽₂` and (E) `lem:torsion` c).

`RelD53InputsM` combines both: `RelD53InputsG` with `fF_zero` replaced by `FFZeroInputs`; `relD53_ofM`.

**Integration.** `RelD53InputsG.toH` (and `RelD53InputsM.toH`) return exactly the Stage 3 type `RelD53InputsH`
(the field `LocalInputs10.relDH`) from the guarded inputs and the premise at `key53`, on modified data: in the
rank locus the data of the input, with `f = f_{𝔽₂} = 0` (in the rank locus `f(D) = 0` for every `D` used,
`RelD53InputsG.f_zero`, from the premise and `fF_zero`); outside it junk values (`OnL = False`, `v = e₀`, `m = 0`).
So the endpoint can replace `relDH : RelD53InputsH …` by `relDM : RelD53InputsM …` and keep the Stage 3
conversion (`relDH := relDM.toH premise53 (ratCusp 53 …) (RedLink.toAt hR 53)`).
-/

namespace Paper57.Stage4.Comp

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.FI Paper57.Stage2.Rel
  Paper57.Stage2.Global Paper57.Stage3.Unify Paper57.Stage3.Final2.RelDH

section RelDG

variable {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}

/-! ## The guarded inputs -/

/-- `RelD53InputsH` with `onL_iff`, `expand_w`, `mw_red` guarded by the rank condition (all other fields copied
verbatim). -/
structure RelD53InputsG (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) (FD : FIData X F) :
    Type 1 where
  /-- the data -/
  B : RelDDataH FD
  /-- (M) as `RelD53InputsH.f_mem` -/
  f_mem : ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 → B.f D ∈ FD.t 53 key53 '' FD.J 53 key53
  /-- (M) as `RelD53InputsH.red_f` -/
  red_f : ∀ D : Multiset (X.Cl 53), FD.redT 53 key53 (B.f D) = B.fF (D.bind R.red)
  /-- (E)+(M), with the (O) remark after `lem:relD`, as `RelD53InputsH.fF_zero` (see `FFZeroInputs` for a
  proof from narrower inputs) -/
  fF_zero : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → B.fF xbar = 0
  /-- (M) **guarded**: where the rank condition holds, `L` is the zero locus of `v_1, …, v_{20}` (for points
  reducing to `x̄`) -/
  onL_iff : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), D.bind R.red = xbar →
      (B.OnL Rd xbar D ↔ B.v Rd xbar D = 0)
  /-- (M) as `RelD53InputsH.w_zero` -/
  w_zero : ∀ l : B.ι, B.w l 0 = 0
  /-- (M) **guarded**: where the rank condition holds, `f^*w_l = Σ_j m_{lj} v_j`, evaluated at `D` reducing to
  `x̄` -/
  expand_w : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 →
      D.bind R.red = xbar → ∀ l : B.ι, B.w l (B.f D) = ∑ j, B.mw Rd xbar D l j * B.v Rd xbar D j
  /-- (M) **guarded**: where the rank condition holds, `m_{lj}(D)` reduces to `m_{lj}(x̄)` -/
  mw_red : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), D.bind R.red = xbar →
      (B.mw Rd xbar D).map PadicInt.toZMod = B.mwbar Rd xbar
  /-- (M) as `RelD53InputsH.tangent` -/
  tangent : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ (a : ZMod 2) (η : Fin 20 → ZMod 2) (l : B.ι),
      B.Tf Rd xbar (a, η) l = ∑ j, B.mwbar Rd xbar l j * η j
  /-- (M) as `RelD53InputsH.rank_ker` -/
  rank_ker : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ ξ : ZMod 2 × (Fin 20 → ZMod 2),
      B.Tf Rd xbar ξ = 0 → ξ.2 = 0
  /-- the data of the descent step -/
  Dd : DescData RD
  /-- (M) as `RelD53InputsH.desc` -/
  desc : DescLink Dd
  /-- (M) as `RelD53InputsH.onL_pt` -/
  onL_pt : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.OnL Rd xbar D →
      ∃ y : Dd.Y2, Dd.deg2 y = 1 ∧ D.bind Dd.bcX = Rd.bind Dd.bcX + Dd.pull2 y

variable {RD : RelData Q F} {R : RedModel X F} {RC : RatCusps X} {FD : FIData X F}

/-- The Stage 3 inputs give the guarded ones (**formally weaker**). -/
def RelD53InputsH.toG (I : RelD53InputsH RD R RC FD) : RelD53InputsG RD R RC FD where
  B := I.B
  f_mem := I.f_mem
  red_f := I.red_f
  fF_zero := I.fF_zero
  onL_iff := fun Rd hRd xbar _ D hD => I.onL_iff Rd hRd xbar D hD
  w_zero := I.w_zero
  expand_w := fun Rd hRd xbar _ D hdeg hD => I.expand_w Rd hRd xbar D hdeg hD
  mw_red := fun Rd hRd xbar _ D hD => I.mw_red Rd hRd xbar D hD
  tangent := I.tangent
  rank_ker := I.rank_ker
  Dd := I.Dd
  desc := I.desc
  onL_pt := I.onL_pt

/-- The rank condition makes `(m̄_{lj})` injective (as `RelDH.mwbar_inj`). -/
theorem RelD53InputsG.mwbar_inj (I : RelD53InputsG RD R RC FD) (Rd : Multiset (X.Cl 53))
    (hRd : ∀ c ∈ Rd, RC.IsRat c) (xbar : Multiset (F.Pt 53))
    (hrank : RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red)) :
    ∀ η : Fin 20 → ZMod 2, (I.B.mwbar Rd xbar).mulVec η = 0 → η = 0 := by
  intro η hη
  apply I.rank_ker Rd hRd xbar hrank (0, η)
  funext l
  rw [I.tangent Rd hRd xbar hrank 0 η l]
  have := congrFun hη l
  simpa [Matrix.mulVec, dotProduct] using this

/-- **`lem:relative` at `53` from the guarded inputs** (the paper's proof, as track D's `relative_of` with the
`g_i` chosen as in `RelDH.cbar_spec`): under the rank condition, a `D` of degree `21` over `ℚ` reducing to `x̄`
with `f(D) = 0` lies on `L`. -/
theorem RelD53InputsG.relative (I : RelD53InputsG RD R RC FD) (Rd : Multiset (X.Cl 53))
    (hRd : ∀ c ∈ Rd, RC.IsRat c) (xbar : Multiset (F.Pt 53))
    (hrank : RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red)) (D : Multiset (X.Cl 53))
    (hdeg : X.divDeg D = 21) (hred : D.bind R.red = xbar) (hf : I.B.f D = 0) : I.B.OnL Rd xbar D := by
  rw [I.onL_iff Rd hRd xbar hrank D hred]
  -- the choice of the `g_i`: a left inverse `c̄` of `(m̄_{lj})`, lifted to `ℤ₂`
  have hex := exists_left_inv (I.B.mwbar Rd xbar) (I.mwbar_inj Rd hRd xbar hrank)
  have hc : I.B.cbar Rd xbar * I.B.mwbar Rd xbar = 1 := by
    rw [RelDDataH.cbar, dif_pos hex]
    exact hex.choose_spec
  set M := I.B.cZ Rd xbar * I.B.mw Rd xbar D
  have hdet : IsUnit M.det := by
    have h1 : PadicInt.toZMod M.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      change (M.map PadicInt.toZMod).det ≠ 0
      rw [Matrix.map_mul, I.B.cZ_map, I.mw_red Rd hRd xbar hrank D hred, hc, Matrix.det_one]
      exact one_ne_zero
    by_contra hnu
    have hmem : M.det ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact h1 hmem
  have hwv : (I.B.mw Rd xbar D).mulVec (I.B.v Rd xbar D) = 0 := by
    funext l
    have := I.expand_w Rd hRd xbar hrank D hdeg hred l
    rw [hf, I.w_zero] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact this.symm
  have hMv : M.mulVec (I.B.v Rd xbar D) = 0 := by
    rw [← Matrix.mulVec_mulVec, hwv, Matrix.mulVec_zero]
  have hinv := Matrix.nonsing_inv_mul M hdet
  calc I.B.v Rd xbar D = (M⁻¹ * M).mulVec (I.B.v Rd xbar D) := by rw [hinv, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]

/-- **`RelD53`** (exactly the type of `RelInputs9.relD`, as `RelDH.relD53_ofH`) from the guarded inputs and the
premise at `key53` (the endpoint's `premise53`, `Kato.premise53_of_core`). -/
theorem relD53_ofG (hP : FD.Premise 53 key53) (I : RelD53InputsG RD R RC FD) : RelD53 RD R RC := by
  intro Rd hRd xbar hrank D hdeg hred
  have hf0 : I.B.f D = 0 := by
    have h0 : (0 : FD.Tgt 53 key53) ∈ FD.t 53 key53 '' FD.J 53 key53 :=
      ⟨0, by simp [FIData.J], map_zero _⟩
    apply hP.2 (I.f_mem D hdeg) h0
    rw [I.red_f, hred, I.fF_zero Rd hRd xbar hrank, map_zero]
  exact onL_of I.B I.Dd I.desc I.onL_pt Rd hRd xbar D hdeg
    (I.relative Rd hRd xbar hrank D hdeg hred hf0)

/-! ## Back to the Stage 3 structure (for the integration) -/

/-- The rank locus: `Rd` rational cuspidal and the rank condition at `x̄`. -/
def Loc (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) (Rd : Multiset (X.Cl 53))
    (xbar : Multiset (F.Pt 53)) : Prop :=
  (∀ c ∈ Rd, RC.IsRat c) ∧ RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red)

/-- In the rank locus, `f(D) = 0` for `D` of degree `21` reducing to `x̄` (premise at `key53` and `fF_zero`). -/
theorem RelD53InputsG.f_zero (hP : FD.Premise 53 key53) (I : RelD53InputsG RD R RC FD)
    {Rd : Multiset (X.Cl 53)} {xbar : Multiset (F.Pt 53)} (hL : Loc RD R RC Rd xbar)
    {D : Multiset (X.Cl 53)} (hdeg : X.divDeg D = 21) (hred : D.bind R.red = xbar) : I.B.f D = 0 := by
  have h0 : (0 : FD.Tgt 53 key53) ∈ FD.t 53 key53 '' FD.J 53 key53 :=
    ⟨0, by simp [FIData.J], map_zero _⟩
  apply hP.2 (I.f_mem D hdeg) h0
  rw [I.red_f, hred, I.fF_zero Rd hL.1 xbar hL.2, map_zero]

open Classical in
/-- The data of `RelD53InputsG.toH`: those of `I` in the rank locus, `f = f_{𝔽₂} = 0` (in the rank locus `f`
vanishes on the divisors used, `f_zero`), and outside the rank locus the junk values `OnL = False`,
`v = e₀`, `m = 0`, `m̄ = 0`. -/
noncomputable def RelD53InputsG.toHData (I : RelD53InputsG RD R RC FD) : RelDDataH FD where
  f := fun _ => 0
  fF := fun _ => 0
  OnL := fun Rd xbar D => if Loc RD R RC Rd xbar then I.B.OnL Rd xbar D else False
  v := fun Rd xbar D => if Loc RD R RC Rd xbar then I.B.v Rd xbar D else fun j => if j = 0 then 1 else 0
  ι := I.B.ι
  w := I.B.w
  mw := fun Rd xbar D => if Loc RD R RC Rd xbar then I.B.mw Rd xbar D else 0
  mwbar := fun Rd xbar => if Loc RD R RC Rd xbar then I.B.mwbar Rd xbar else 0
  Tf := I.B.Tf

open Classical in
/-- **`RelD53InputsH`** (exactly the Stage 3 type of `LocalInputs10.relDH`) from the guarded inputs and the
premise at `key53`, on the data `toHData` (changed only by junk values outside the rank locus and by `f = 0`). So
the endpoint can replace `relDH` by `RelD53InputsG` (or `RelD53InputsM`) and keep the Stage 3 conversion. -/
noncomputable def RelD53InputsG.toH (hP : FD.Premise 53 key53) (I : RelD53InputsG RD R RC FD) :
    RelD53InputsH RD R RC FD where
  B := I.toHData
  f_mem _ _ := ⟨0, by simp [FIData.J], map_zero _⟩
  red_f _ := map_zero _
  fF_zero _ _ _ _ := rfl
  onL_iff Rd hRd xbar D hred := by
    change (if Loc RD R RC Rd xbar then I.B.OnL Rd xbar D else False) ↔
      (if Loc RD R RC Rd xbar then I.B.v Rd xbar D else fun j : Fin 20 => if j = 0 then (1 : ℤ_[2]) else 0) = 0
    by_cases hL : Loc RD R RC Rd xbar
    · rw [if_pos hL, if_pos hL]; exact I.onL_iff Rd hRd xbar hL.2 D hred
    · rw [if_neg hL, if_neg hL]
      refine ⟨False.elim, fun h => ?_⟩
      have := congrFun h 0
      simp at this
  w_zero := I.w_zero
  expand_w Rd hRd xbar D hdeg hred l := by
    change I.B.w l 0 = ∑ j, (if Loc RD R RC Rd xbar then I.B.mw Rd xbar D else 0) l j *
      (if Loc RD R RC Rd xbar then I.B.v Rd xbar D else fun j : Fin 20 => if j = 0 then (1 : ℤ_[2]) else 0) j
    by_cases hL : Loc RD R RC Rd xbar
    · rw [if_pos hL, if_pos hL, ← I.f_zero hP hL hdeg hred]
      exact I.expand_w Rd hRd xbar hL.2 D hdeg hred l
    · rw [if_neg hL, if_neg hL]
      exact (I.w_zero l).trans (Finset.sum_eq_zero fun j _ => by
        show (0 : ℤ_[2]) * _ = 0
        exact zero_mul _).symm
  mw_red Rd hRd xbar D hred := by
    change (if Loc RD R RC Rd xbar then I.B.mw Rd xbar D else 0).map PadicInt.toZMod =
      (if Loc RD R RC Rd xbar then I.B.mwbar Rd xbar else 0)
    by_cases hL : Loc RD R RC Rd xbar
    · rw [if_pos hL, if_pos hL]; exact I.mw_red Rd hRd xbar hL.2 D hred
    · rw [if_neg hL, if_neg hL]; exact Matrix.map_zero _ (map_zero _)
  tangent Rd hRd xbar hrank a η l := by
    change I.B.Tf Rd xbar (a, η) l = ∑ j, (if Loc RD R RC Rd xbar then I.B.mwbar Rd xbar else 0) l j * η j
    rw [if_pos ⟨hRd, hrank⟩]; exact I.tangent Rd hRd xbar hrank a η l
  rank_ker Rd hRd xbar hrank ξ h := I.rank_ker Rd hRd xbar hrank ξ h
  Dd := I.Dd
  desc := I.desc
  onL_pt Rd hRd xbar D hdeg hOn := by
    change (if Loc RD R RC Rd xbar then I.B.OnL Rd xbar D else False) at hOn
    by_cases hL : Loc RD R RC Rd xbar
    · rw [if_pos hL] at hOn; exact I.onL_pt Rd hRd xbar D hdeg hOn
    · rw [if_neg hL] at hOn; exact hOn.elim

/-! ## `fF_zero` from narrower inputs -/

/-- The narrower inputs of the remark after `lem:relD` at `(53, key53, 21, 1)` (`fF_zero`), for the map
`fF = f_{𝔽₂}` (`RelDDataH.fF`). -/
structure FFZeroInputs (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) (FD : FIData X F)
    (fF : Multiset (F.Pt 53) → FD.TgtF 53 key53) : Type 1 where
  /-- `Pic(X₁(53)_{𝔽₂})` -/
  PicF : Type
  [grp : AddCommGroup PicF]
  /-- the class of a closed point of `X₁(53)_{𝔽₂}` -/
  clsF : F.Pt 53 → PicF
  /-- `t = (⟨10⟩ - 1)A₃ : J₁(53)_{𝔽₂} → J^ν_{𝔽₂}` (the `t` of `FD` at `key53`), extended to `Pic` by `t(c̄₀) = 0` -/
  tF : PicF →+ FD.TgtF 53 key53
  /-- `A₃` on `Pic(X₁(53)_{𝔽₂})` -/
  A3F : PicF →+ PicF
  /-- `⟨10⟩` on `Pic(X₁(53)_{𝔽₂})` -/
  dia10F : PicF →+ PicF
  /-- the closed points of degree `1` of `Y_{𝔽₂}` (`Y = X₁(53)/⟨10⟩`), i.e. `Y(𝔽₂)` -/
  YF : Type
  /-- `π^*y` on `X₁(53)_{𝔽₂}` -/
  pullF : YF → Multiset (F.Pt 53)
  /-- the reduction `c̄₀` of the base cusp -/
  c0 : F.Pt 53
  /-- (M) `c̄₀` is the reduction of a rational cusp `c₀` -/
  c0_lift : ∃ c : X.Cl 53, RC.IsRat c ∧ R.red c = {c0}
  /-- (M) the presupposition of the rank condition (meaning of `RD.RankCond`, as for `rank_ker`): `x̄` has degree
  `21` and lies on `L_k = R̄ + π^*Y_k^{(1)}`, i.e. `x̄ = R̄ + π^*y` for a point `y ∈ Y(𝔽₂)` -/
  rank_onL : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) →
      F.divDeg xbar = 21 ∧ ∃ y : YF, xbar = Rd.bind R.red + pullF y
  /-- (M) `f_{𝔽₂}(Z) = t[Z - 21c̄₀]` for `Z` effective of degree `21` (definition of `f_{t,21}`,
  `02_notation.tex:139`) -/
  fF_def : ∀ Z : Multiset (F.Pt 53), F.divDeg Z = 21 →
    fF Z = tF ((Z.map clsF).sum - 21 • clsF c0)
  /-- (M) `t = ι ∘ A₃ ∘ (⟨10⟩ - 1)` (`t = (⟨10⟩ - 1)A₃`), so `t` kills the classes `c` with `A₃(⟨10⟩c - c) = 0` -/
  t_ker : ∀ c : PicF, A3F (dia10F c - c) = 0 → tF c = 0
  /-- (M) `⟨10⟩` on classes is induced by `⟨10⟩` on closed points -/
  dia_cls : ∀ z : F.Pt 53, dia10F (clsF z) = clsF (F.dia 10 z)
  /-- (M) `π^*y` is `⟨10⟩`-invariant (`π ∘ ⟨10⟩ = π`) -/
  pull_inv : ∀ y : YF, (pullF y).map (F.dia 10) = pullF y
  /-- (E)+(M) `lem:torsion` c) (`02_notation.tex:68`: `A_q c = 0` for every rational cusp `c`, as divisors),
  reduced modulo `2`: `A₃` kills the class of the reduction of a rational cusp -/
  A3_cusp : ∀ c : X.Cl 53, RC.IsRat c → A3F ((R.red c).map clsF).sum = 0

attribute [instance] FFZeroInputs.grp

/-- **The remark after `lem:relD`** (`fF_zero`, exactly its type): `f` vanishes at `x̄` whenever the rank
condition holds, from `FFZeroInputs` and the endpoint's `RatCuspLink RC R 53`, `RedLinkAt R 53`. -/
theorem fF_zero_of {fF : Multiset (F.Pt 53) → FD.TgtF 53 key53} (I : FFZeroInputs RD R RC FD fF)
    (hRC : RatCuspLink RC R 53) (hR : RedLinkAt R 53) :
    ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
      RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → fF xbar = 0 := by
  intro Rd hRd xbar hrank
  obtain ⟨hdeg, y, rfl⟩ := I.rank_onL Rd hRd xbar hrank
  rw [I.fF_def _ hdeg]
  apply I.t_ker
  have h10 : ¬ 53 ∣ 10 := by norm_num
  -- `⟨10⟩` on the class of an effective divisor
  have hdiaZ : ∀ Z : Multiset (F.Pt 53),
      I.dia10F (Z.map I.clsF).sum = ((Z.map (F.dia 10)).map I.clsF).sum := by
    intro Z
    rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => I.dia_cls z)
  -- `A₃` kills the class of the reduction of a rational cuspidal divisor
  have hA : ∀ M : Multiset (X.Cl 53), (∀ c ∈ M, RC.IsRat c) →
      I.A3F ((M.bind R.red).map I.clsF).sum = 0 := by
    intro M hM
    rw [Multiset.map_bind, Multiset.sum_bind, map_multiset_sum, Multiset.map_map]
    refine Multiset.sum_eq_zero fun u hu => ?_
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hu
    exact I.A3_cusp c (hM c hc)
  have hRdia : ∀ M : Multiset (X.Cl 53), (M.bind R.red).map (F.dia 10) = (M.map (X.dia 10)).bind R.red := by
    intro M
    rw [Multiset.map_bind, Multiset.bind_map]
    exact Multiset.bind_congr fun c _ => (hR.red_dia 10 c h10).symm
  obtain ⟨c, hc, hcr⟩ := I.c0_lift
  have hc10 : R.red (X.dia 10 c) = {F.dia 10 I.c0} := by
    rw [hR.red_dia 10 c h10, hcr, Multiset.map_singleton]
  have hA0 : I.A3F (I.clsF I.c0) = 0 := by
    have := I.A3_cusp c hc
    rwa [hcr, Multiset.map_singleton, Multiset.sum_singleton] at this
  have hA10 : I.A3F (I.clsF (F.dia 10 I.c0)) = 0 := by
    have := I.A3_cusp (X.dia 10 c) (hRC.rat_dia 10 c h10 hc)
    rwa [hc10, Multiset.map_singleton, Multiset.sum_singleton] at this
  have hRd10 : ∀ c ∈ Rd.map (X.dia 10), RC.IsRat c := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hc'
    exact hRC.rat_dia 10 c h10 (hRd c hc)
  have hS : I.dia10F (((Rd.bind R.red + I.pullF y).map I.clsF).sum - 21 • I.clsF I.c0)
      - (((Rd.bind R.red + I.pullF y).map I.clsF).sum - 21 • I.clsF I.c0)
      = (((Rd.map (X.dia 10)).bind R.red).map I.clsF).sum - ((Rd.bind R.red).map I.clsF).sum
        - 21 • (I.clsF (F.dia 10 I.c0) - I.clsF I.c0) := by
    rw [map_sub, map_nsmul, hdiaZ, I.dia_cls, Multiset.map_add, I.pull_inv, hRdia]
    simp only [Multiset.map_add, Multiset.sum_add, smul_sub]
    abel
  rw [hS, map_sub, map_sub, map_nsmul, map_sub, hA _ hRd10, hA _ hRd, hA0, hA10]
  simp

/-! ## Both -/

/-- `RelD53InputsG` with `fF_zero` replaced by `FFZeroInputs` (for `B.fF`). -/
structure RelD53InputsM (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) (FD : FIData X F) :
    Type 1 where
  /-- the data -/
  B : RelDDataH FD
  /-- (M) as `RelD53InputsH.f_mem` -/
  f_mem : ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 → B.f D ∈ FD.t 53 key53 '' FD.J 53 key53
  /-- (M) as `RelD53InputsH.red_f` -/
  red_f : ∀ D : Multiset (X.Cl 53), FD.redT 53 key53 (B.f D) = B.fF (D.bind R.red)
  /-- (M), (E)+(M) the narrower inputs of the remark after `lem:relD` (`fF_zero_of`) -/
  ffz : FFZeroInputs RD R RC FD B.fF
  /-- (M) guarded, as `RelD53InputsG.onL_iff` -/
  onL_iff : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), D.bind R.red = xbar →
      (B.OnL Rd xbar D ↔ B.v Rd xbar D = 0)
  /-- (M) as `RelD53InputsH.w_zero` -/
  w_zero : ∀ l : B.ι, B.w l 0 = 0
  /-- (M) guarded, as `RelD53InputsG.expand_w` -/
  expand_w : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 →
      D.bind R.red = xbar → ∀ l : B.ι, B.w l (B.f D) = ∑ j, B.mw Rd xbar D l j * B.v Rd xbar D j
  /-- (M) guarded, as `RelD53InputsG.mw_red` -/
  mw_red : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ D : Multiset (X.Cl 53), D.bind R.red = xbar →
      (B.mw Rd xbar D).map PadicInt.toZMod = B.mwbar Rd xbar
  /-- (M) as `RelD53InputsH.tangent` -/
  tangent : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ (a : ZMod 2) (η : Fin 20 → ZMod 2) (l : B.ι),
      B.Tf Rd xbar (a, η) l = ∑ j, B.mwbar Rd xbar l j * η j
  /-- (M) as `RelD53InputsH.rank_ker` -/
  rank_ker : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ ξ : ZMod 2 × (Fin 20 → ZMod 2),
      B.Tf Rd xbar ξ = 0 → ξ.2 = 0
  /-- the data of the descent step -/
  Dd : DescData RD
  /-- (M) as `RelD53InputsH.desc` -/
  desc : DescLink Dd
  /-- (M) as `RelD53InputsH.onL_pt` -/
  onL_pt : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.OnL Rd xbar D →
      ∃ y : Dd.Y2, Dd.deg2 y = 1 ∧ D.bind Dd.bcX = Rd.bind Dd.bcX + Dd.pull2 y

/-- `RelD53InputsG` from `RelD53InputsM` (`fF_zero` by `fF_zero_of`). -/
def RelD53InputsM.toG (I : RelD53InputsM RD R RC FD) (hRC : RatCuspLink RC R 53) (hR : RedLinkAt R 53) :
    RelD53InputsG RD R RC FD :=
  { I with fF_zero := fF_zero_of I.ffz hRC hR }

/-- **`RelD53`** (exactly the type of `RelInputs9.relD`) from `RelD53InputsM`, the premise at `key53` and the
endpoint's `RatCuspLink RC R 53`, `RedLinkAt R 53`. Replaces `RelDH.relD53_ofH`. -/
theorem relD53_ofM (hP : FD.Premise 53 key53) (I : RelD53InputsM RD R RC FD) (hRC : RatCuspLink RC R 53)
    (hR : RedLinkAt R 53) : RelD53 RD R RC :=
  relD53_ofG hP (I.toG hRC hR)

/-- **`RelD53InputsH`** (the Stage 3 field `LocalInputs10.relDH`, exactly its type) from `RelD53InputsM`, the
premise at `key53` and the endpoint's `RatCuspLink RC R 53`, `RedLinkAt R 53`. -/
noncomputable def RelD53InputsM.toH (hP : FD.Premise 53 key53) (I : RelD53InputsM RD R RC FD)
    (hRC : RatCuspLink RC R 53) (hR : RedLinkAt R 53) : RelD53InputsH RD R RC FD :=
  (I.toG hRC hR).toH hP

end RelDG

end Paper57.Stage4.Comp
