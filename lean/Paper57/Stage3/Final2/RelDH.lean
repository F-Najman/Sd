import Paper57.Stage3.Narrow.FIbRelD

/-!
# Paper 57, Stage 3, track H: the choice of the `g_i` in `lem:relative`, the descent of `prop:53`, `inj`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, lines 160–166:

> **`lem:relative`** […] Let `Φ : S → A` be a morphism to a smooth group scheme over `W` with `Φ(L) = 0`, and
> suppose that the kernel of the tangent map of `Φ_k` at `x̄` is the tangent space of `L_k`. Then every
> `D ∈ S(W)` reducing to `x̄` with `Φ(D) = 0` lies on `L`. *Proof.* Choose formal coordinates
> `u_1, …, u_r, v_1, …, v_{d-r}` at `x̄` such that `L` is given by `v = 0`, and functions `g_1, …, g_{d-r}`
> on `A` vanishing at `0` such that the differentials of the `Φ^*g_i` at `x̄` are linearly independent,
> which is possible by the assumption on the tangent map. As the `Φ^*g_i` vanish on `L`, we can write
> `Φ^*g_i = Σ_j m_{ij} v_j`, and the matrix `(m_{ij})` is invertible at `x̄` […].

Track D's `FIbRelD.RelD53Inputs` (the former field `RelInputs10.relDIn`; since e2e6f99 `Final.lean` has `LocalInputs10.relDH : RelD53InputsH … fi.FD` and applies `relD53_ofH fi.premise53`) has the data `g`, `mm`, `mbar`
free and the (O)+(M) field `mbar_det` (rank condition ⇒ `det (m_{ij}(x̄)) ≠ 0`, i.e. the `g_i` were chosen as
the paper says), the (O)+(M) field `onL` (points of `L`, with the descent step "`π_*(D + B - R) = 13y` is
defined over `ℚ`, so `y` is a rational point of `Y`" of the proof of `prop:53`, `06_exceptions.tex`), and the
field `inj`, which repeats `FIInputs10.premise53` on unlinked data (review D, should-fixes 2, 3, 4). Here:

* `RelD53InputsH RD R RC FD` has no `g`, `mm`, `mbar`, no `mbar_det` and no `inj`. Instead it has formal
  coordinates `w_l` (`l ∈ ι`, `ι` finite) of the Néron model of `J₁(53)^ν` over `ℤ₂` at `0`, the (M)
  expansions `f^*w_l = Σ_j m_{lj} v_j` (as for the `g_i` in D's `expand`, `m_red`), the tangent map `Tf` of
  `f_{𝔽₂}` at `x̄` in these coordinates (M), and the (M) meaning of the abstract predicate `RD.RankCond`:
  the kernel of `Tf` lies in the tangent space of `L_{𝔽₂}`. The target `J₁(53)^ν` and reduction are those
  of `FD` at `key53` ((M) identification: the `t = (⟨10⟩ - 1)A₃` of `lem:relD` is the `t` of `FD` at
  `key53`), so that `inj` is `premise53.2`. In place of `onL`: (M) `onL_pt` (a point of `L` is `R + π^*y` over
  `ℚ₂`, `y ∈ Y(ℚ₂)`) and (M) `DescLink` (base change to `ℚ₂` is reduced, preserves degrees, is injective,
  commutes with `π^*`, `π_*`; `π_*π^* = 13`).
* Proved: the paper's choice of the `g_i` (`exists_left_inv`, `cbar_spec`): the rank condition makes
  `(m̄_{lj})` injective on `𝔽₂^{20}`, so there is `c̄ ∈ 𝔽₂^{20 × ι}` with `c̄ (m̄_{lj}) = 1`; with
  `g_i = Σ_l c_{il} w_l` (`c_{il} ∈ {0, 1} ⊆ ℤ₂` lifting `c̄_{il}`) the matrix `(m_{ij}(x̄)) = c̄ (m̄_{lj})` is the
  identity. The `g_i` are formal functions on `J₁(53)^ν_{ℤ₂}` at `0` (linear forms in the `w_l`), which is all
  the proof of `lem:relative` uses (they are evaluated only at points reducing to `0`).
* Proved: the descent step (`descent`, `onL_of`): from `D = R + π^*y` over `ℚ₂`, `π_*D = π_*R + 13y`; as
  `π_*D`, `π_*R` are rational, the fibre of the closed point `e` below `y` is `{y}`, so `y = e ⊗ ℚ₂`, `deg e = 1`
  and `D = R + π^*e` (base change is injective).
* `toRelD53Inputs hP I : RelD53Inputs RD R RC` (exactly the type of the former field `RelInputs10.relDIn`) builds D's data
  `B` (`g`, `mm`, `mbar` from the chosen `c̄`) and proves all its fields: `inj` from `hP : FD.Premise 53
  key53` (the endpoint's `FIInputs10.premise53`), `mbar_det`, `g_zero`, `expand`, `m_red` from the
  narrower fields, `onL` by `onL_of`; `f_mem`, `red_f`, `fF_zero`, `onL_iff` are copied (with
  `B.Tgt = FD.Tgt 53 key53`).
* `relD53_ofH hP I : RelD53 RD R RC` (exactly the type of `RelInputs9.relD`).

Integration note: `FIInputs10` (field `fi` of `LocalInputs10`) is declared after `rel` and depends on
`rel.orb53`, so `RelD53InputsH … fi.FD` cannot be a field of `RelInputs10`; it fits as a new field of
`LocalInputs10` after `fi` (with `rel.RD`, `C.toCore3.R`, the core's `RC`), with `relD` of `RelInputs9`
given by `relD53_ofH fi.premise53 relDH`.
-/

namespace Paper57.Stage3.Final2.RelDH

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.FI Paper57.Stage2.Rel
  Paper57.Stage2.Global Paper57.Stage3.Unify Paper57.Stage3.Narrow.FIbRelD

/-! ## Linear algebra (genuine) -/

/-- Over a field, a matrix `N` (`ι × κ`, `κ`, `ι` finite) with `N η = 0 ⇒ η = 0` has a left inverse. -/
theorem exists_left_inv {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (N : Matrix ι κ K) (h : ∀ η : κ → K, N.mulVec η = 0 → η = 0) :
    ∃ c : Matrix κ ι K, c * N = 1 := by
  have hker : LinearMap.ker N.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro η hη; exact h η hη
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective N.mulVecLin hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : LinearMap.toMatrix' N.mulVecLin = N := LinearMap.toMatrix'_toLin' N
  rw [← this, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

/-! ## Data -/

section RelD

variable {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}

/-- Data for `lem:relD` at `(53, key53, 21, 1)` (`t = (⟨10⟩ - 1)A₃` on `J₁(53)`, `H' = ⟨10⟩`, `d = 21`,
`r = 1`), over `FD` (whose `Tgt 53 key53`, `TgtF 53 key53`, `redT 53 key53` are `J₁(53)^ν(ℚ)`,
`J₁(53)^ν(𝔽₂)` and reduction). As track D's `RelDData`, without `g`, `mm`, `mbar`, with formal coordinates
`w_l` of `J₁(53)^ν_{ℤ₂}` at `0`, their expansions and the tangent map of `f_{𝔽₂}`. -/
structure RelDDataH {X : X1Model} {F : F2Model} (FD : FIData X F) : Type 1 where
  /-- `f = f_{t,21}` on effective divisors of degree `21` over `ℚ`: `D ↦ t[D - 21c₀]` -/
  f : Multiset (X.Cl 53) → FD.Tgt 53 key53
  /-- `f_{𝔽₂}` on `X₁(53)^{(21)}(𝔽₂)` -/
  fF : Multiset (F.Pt 53) → FD.TgtF 53 key53
  /-- `OnL R x̄ D`: the point of `X₁(53)^{(21)}(ℤ₂)` given by `D` lies on `L = R + π^*Y^{(1)}` (as in
  `RelDData.OnL`) -/
  OnL : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Prop
  /-- the formal coordinates `v_1, …, v_{20}` at `x̄` cutting out `L` (with `u_1` they form formal
  coordinates of `X₁(53)^{(21)}_{ℤ₂}` at `x̄`), evaluated at `D` (for `R`, `x̄`), as in `RelDData.v` -/
  v : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Fin 20 → ℤ_[2]
  /-- an index set for formal coordinates of `J₁(53)^ν_{ℤ₂}` at `0` (smooth over `ℤ₂`; `#ι` is the
  dimension) -/
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  /-- the formal coordinates `w_l` of `J₁(53)^ν_{ℤ₂}` at `0`, on the points of `J₁(53)^ν(ℚ)` reducing to `0`
  (junk elsewhere) -/
  w : ι → FD.Tgt 53 key53 → ℤ_[2]
  /-- the matrix `(m_{lj})` with `f^*w_l = Σ_j m_{lj} v_j`, evaluated at the point `D` (for `R`, `x̄`) -/
  mw : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Matrix ι (Fin 20) ℤ_[2]
  /-- the matrix `(m_{lj}(x̄))` over the residue field `𝔽₂` -/
  mwbar : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Matrix ι (Fin 20) (ZMod 2)
  /-- the tangent map of `f_{𝔽₂}` at `x̄` (for `R`), in coordinates: a tangent vector `ξ` of
  `X₁(53)^{(21)}_{𝔽₂}` at `x̄` is `(du_1(ξ), (dv_j(ξ))_j) ∈ 𝔽₂ × 𝔽₂^{20}`, and `Tf ξ = (dw_l(T f ξ))_l ∈ 𝔽₂^ι` -/
  Tf : Multiset (X.Cl 53) → Multiset (F.Pt 53) → ZMod 2 × (Fin 20 → ZMod 2) → ι → ZMod 2

attribute [instance] RelDDataH.fι RelDDataH.dι

namespace RelDDataH

variable {FD : FIData X F} (B : RelDDataH FD)

open Classical in
/-- **The choice of the `g_i`** (over `𝔽₂`): a left inverse `c̄` of `(m̄_{lj})` if there is one (by the
rank condition there is, `cbar_spec`), `0` otherwise. -/
noncomputable def cbar (Rd : Multiset (X.Cl 53)) (xbar : Multiset (F.Pt 53)) :
    Matrix (Fin 20) B.ι (ZMod 2) :=
  if h : ∃ c : Matrix (Fin 20) B.ι (ZMod 2), c * B.mwbar Rd xbar = 1 then h.choose else 0

/-- The lift `c_{il} ∈ {0, 1} ⊆ ℤ₂` of `c̄_{il}`; `g_i = Σ_l c_{il} w_l`. -/
noncomputable def cZ (Rd : Multiset (X.Cl 53)) (xbar : Multiset (F.Pt 53)) :
    Matrix (Fin 20) B.ι ℤ_[2] :=
  fun i l => (((B.cbar Rd xbar i l).val : ℕ) : ℤ_[2])

/-- Track D's `RelDData`, with `g_i = Σ_l c_{il} w_l` (so `m_{ij} = Σ_l c_{il} m_{lj}` and
`m_{ij}(x̄) = (c̄ m̄)_{ij}`), `t(J₁(53)(ℚ)) = t(ker deg)` and the target and reduction of `FD` at `key53`. -/
noncomputable def toData : RelDData X F where
  Tgt := FD.Tgt 53 key53
  TgtF := FD.TgtF 53 key53
  redT := FD.redT 53 key53
  tJ := (FD.pdeg 53 key53).ker.map (FD.t 53 key53)
  f := B.f
  fF := B.fF
  OnL := B.OnL
  v := B.v
  g := fun Rd xbar i P => ∑ l, B.cZ Rd xbar i l * B.w l P
  mm := fun Rd xbar D => B.cZ Rd xbar * B.mw Rd xbar D
  mbar := fun Rd xbar => B.cbar Rd xbar * B.mwbar Rd xbar

theorem cZ_map (Rd : Multiset (X.Cl 53)) (xbar : Multiset (F.Pt 53)) :
    (B.cZ Rd xbar).map PadicInt.toZMod = B.cbar Rd xbar := by
  ext i l
  simp only [cZ, Matrix.map_apply, map_natCast, ZMod.natCast_zmod_val]

end RelDDataH

/-- Data for the descent step of the proof of `prop:53`: closed points of `X₁(53)_{ℚ₂}` and `Y_{ℚ₂}`
(`Y = X₁(53)/⟨10⟩`), base change of closed points from `ℚ` to `ℚ₂`, `π^*`, `π_*` over `ℚ₂` and `π_*` over `ℚ`. -/
structure DescData {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F) :
    Type 1 where
  /-- closed points of `X₁(53)_{ℚ₂}` -/
  X2 : Type
  /-- closed points of `Y_{ℚ₂}` -/
  Y2 : Type
  /-- base change of a closed point `x` of `X₁(53)` over `ℚ`: the sum of the closed points of `X₁(53)_{ℚ₂}`
  above it -/
  bcX : X.Cl 53 → Multiset X2
  /-- base change of a closed point `e` of `Y` over `ℚ`: the sum of the closed points of `Y_{ℚ₂}` above it -/
  bc : (RD.Y 53 key53).Cl → Multiset Y2
  /-- `y` lies over the closed point `e` of `Y` (the image of `y` under `Y_{ℚ₂} → Y` is `e`) -/
  Over : Y2 → (RD.Y 53 key53).Cl → Prop
  /-- the degree `[ℚ₂(y) : ℚ₂]` -/
  deg2 : Y2 → ℕ
  /-- `π^*y` over `ℚ₂` -/
  pull2 : Y2 → Multiset X2
  /-- `π_*x` over `ℚ₂` -/
  push2 : X2 → Multiset Y2
  /-- `π_*x` over `ℚ` -/
  pushQ : X.Cl 53 → Multiset (RD.Y 53 key53).Cl

/-- (M) The facts about base change and `π` used in the descent step (all standard: base change from `ℚ` to
`ℚ₂` of a closed point is the reduced sum of the closed points above it, characteristic `0`; it preserves
degrees, is injective on effective divisors and commutes with `π^*`, `π_*`; `π_*π^* = deg π = 13`). -/
structure DescLink {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} {RD : RelData Q F}
    (Dd : DescData RD) : Prop where
  /-- a closed point of `Y_{ℚ₂}` lies over at most one closed point of `Y` -/
  over_unique : ∀ y e e', Dd.Over y e → Dd.Over y e' → e = e'
  /-- base change is reduced (characteristic `0`) -/
  bc_nodup : ∀ e, (Dd.bc e).Nodup
  /-- the support of the base change of `e` is the set of closed points over `e` -/
  mem_bc : ∀ e y, y ∈ Dd.bc e ↔ Dd.Over y e
  /-- base change preserves degrees: `deg e = Σ_{y ∈ e ⊗ ℚ₂} [ℚ₂(y) : ℚ₂]` -/
  deg_bc : ∀ e, (RD.Y 53 key53).deg e = ((Dd.bc e).map Dd.deg2).sum
  /-- base change is injective on effective divisors of `X₁(53)` -/
  bcX_inj : ∀ D D' : Multiset (X.Cl 53), D.bind Dd.bcX = D'.bind Dd.bcX → D = D'
  /-- base change commutes with `π^*` -/
  pull_bc : ∀ e, (RD.pull e).bind Dd.bcX = (Dd.bc e).bind Dd.pull2
  /-- base change commutes with `π_*` -/
  push_bc : ∀ x, (Dd.bcX x).bind Dd.push2 = (Dd.pushQ x).bind Dd.bc
  /-- `π_*π^* = deg π = 13` (`#⟨10⟩ = 13`) on `Y_{ℚ₂}` -/
  push_pull : ∀ y, (Dd.pull2 y).bind Dd.push2 = 13 • {y}

/-! ## Inputs -/

/-- The narrower inputs of `lem:relD` at `(53, key53, 21, 1)`, for the abstract data `RD` (with its rank
condition `RD.RankCond`), the reduction `R`, the rational cusps `RC` and the formal-immersion data `FD`
(target `J₁(53)^ν` at `key53`). As track D's `RelD53Inputs` without `inj`, `g_zero`, `expand`, `m_red`,
`mbar_det`, `onL` (proved in `toRelD53Inputs`), with the narrower (M) fields `w_zero`, `expand_w`, `mw_red`,
`tangent`, `rank_ker`, `desc`, `onL_pt`. No field is tagged (O) any more; `fF_zero` ((E)+(M)) still uses the
(O) remark after `lem:relD`. Categories: (E) external theorem, (M) model link. -/
structure RelD53InputsH (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) (FD : FIData X F) :
    Type 1 where
  /-- the data -/
  B : RelDDataH FD
  /-- (M) `f(D) = t[D - 21c₀]` with `t` the map of `FD` at `key53` (the identification of the `t` of
  `lem:relD` with that of the premise `FIInputs10.premise53`, both `(⟨10⟩ - 1)A₃` on `J₁(53)`), so
  `f(D) ∈ t(J₁(53)(ℚ))` for `D` of degree `21` over `ℚ` (`D - 21c₀` has degree `0`) -/
  f_mem : ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 → B.f D ∈ FD.t 53 key53 '' FD.J 53 key53
  /-- (M) reduction modulo `2` commutes with `f` (as `RelD53Inputs.red_f`) -/
  red_f : ∀ D : Multiset (X.Cl 53), FD.redT 53 key53 (B.f D) = B.fF (D.bind R.red)
  /-- (E)+(M), with the (O) remark after `lem:relD`, as `RelD53Inputs.fF_zero`: `f` vanishes at `x̄`: the
  rank condition presupposes that `x̄` lies on `L_k = R̄ + π^*Y_k^{(1)}`, and `f` vanishes on `L`, as `t`
  kills `π^*J_Y` and `t[R + π^*E₀ - 21c₀] = A₃[(⟨10⟩ - 1)R - 21(⟨10⟩ - 1)c₀] = 0` for a rational cuspidal
  `R` (`lem:torsion` c); the paragraph after `lem:relD`) -/
  fF_zero : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → B.fF xbar = 0
  /-- (M) (no `RankCond` guard, inherited from track D: outside the rank locus it holds with junk values; Stage 3 review of track H, should-fix 1) `L` is the zero locus of `v_1, …, v_{20}` (for points reducing to `x̄`), as
  `RelD53Inputs.onL_iff` -/
  onL_iff : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), D.bind R.red = xbar → (B.OnL Rd xbar D ↔ B.v Rd xbar D = 0)
  /-- (M) the formal coordinates `w_l` of `J₁(53)^ν_{ℤ₂}` at `0` vanish at `0` -/
  w_zero : ∀ l : B.ι, B.w l 0 = 0
  /-- (M) (no `RankCond` guard, as `onL_iff`) `f^*w_l` vanishes on `L` (`f` vanishes on `L` and `w_l(0) = 0`), so `f^*w_l = Σ_j m_{lj} v_j` in
  the completed local ring at `x̄`; evaluated at a point `D` reducing to `x̄` (as `RelD53Inputs.expand`,
  for the coordinates `w_l` instead of the `g_i`) -/
  expand_w : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → D.bind R.red = xbar → ∀ l : B.ι,
      B.w l (B.f D) = ∑ j, B.mw Rd xbar D l j * B.v Rd xbar D j
  /-- (M) (no `RankCond` guard, as `onL_iff`) `m_{lj}(D)` reduces to `m_{lj}(x̄)` (as `RelD53Inputs.m_red`) -/
  mw_red : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), D.bind R.red = xbar →
      (B.mw Rd xbar D).map PadicInt.toZMod = B.mwbar Rd xbar
  /-- (M) the tangent map of `f_{𝔽₂}` at `x̄` in the coordinates `(u_1, v)` at `x̄` and `w` at `0` (chain
  rule): `dw_l(T f ξ) = d(f^*w_l)(x̄)(ξ) = Σ_j m_{lj}(x̄) dv_j(ξ)`, as `f^*w_l = Σ_j m_{lj} v_j` and
  `v_j(x̄) = 0`; where the rank condition holds (it presupposes `x̄ ∈ L_k`, `L` smooth at `x̄`) -/
  tangent : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ (a : ZMod 2) (η : Fin 20 → ZMod 2) (l : B.ι),
      B.Tf Rd xbar (a, η) l = ∑ j, B.mwbar Rd xbar l j * η j
  /-- (M) the meaning of the abstract predicate `RD.RankCond` (`Stage2/Rel/Core.lean`, docstring of
  `RelData.RankCond`: "the kernel of the tangent map of `f_{𝔽₂}` at `x̄` is the tangent space of `L_{𝔽₂}`"),
  the inclusion that is used: the kernel of `Tf` lies in `T_{x̄} L_{𝔽₂} = {ξ : dv_j(ξ) = 0 for all j}` (the
  other inclusion holds as `f` vanishes on `L`) -/
  rank_ker : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → ∀ ξ : ZMod 2 × (Fin 20 → ZMod 2),
      B.Tf Rd xbar ξ = 0 → ξ.2 = 0
  /-- the data of the descent step (closed points over `ℚ₂`, base change, `π^*`, `π_*`) -/
  Dd : DescData RD
  /-- (M) the facts about base change to `ℚ₂` and `π` used in the descent step -/
  desc : DescLink Dd
  /-- (M) the points of `L = R + π^*Y^{(1)}`: a point `D` of `X₁(53)^{(21)}(ℤ₂)` on `L` is `R + π^*y` with `y` a
  point of `Y^{(1)}(ℤ₂) = Y(ℚ₂)` (`Y` is proper; `y` a closed point of `Y_{ℚ₂}` of degree `1`), as divisors on
  `X₁(53)_{ℚ₂}` (definition of `L` as the image of `y ↦ R + π^*y`). Replaces, with `desc` and the proved
  descent (`onL_of`), track D's field `RelD53Inputs.onL` (category O+M) -/
  onL_pt : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.OnL Rd xbar D →
      ∃ y : Dd.Y2, Dd.deg2 y = 1 ∧ D.bind Dd.bcX = Rd.bind Dd.bcX + Dd.pull2 y

variable {RD : RelData Q F} {R : RedModel X F} {RC : RatCusps X} {FD : FIData X F}

/-! ## The descent step of `prop:53` (genuine) -/

/-- **Descent** ("`π_*(D + B - R) = 13y` is defined over `ℚ`, so `y` is a rational point of `Y`"): if the
base change of a closed point `e` (over `ℚ`) is the reduced sum of the closed points above it, and
`M₁ ⊗ ℚ₂ = M₂ ⊗ ℚ₂ + n[y]` with `n ≠ 0` for effective divisors `M₁`, `M₂` over `ℚ`, then `[y]` is the base
change of a closed point `e` over `ℚ` (the fibre of `e` is `{y}`: a second point `y'` of the fibre would
have multiplicity `mult_e(M₁) = mult_e(M₂)` in `M₁ ⊗ ℚ₂`, against `mult_e(M₁) = mult_e(M₂) + n` from `y`). -/
theorem descent {Yc Y2 : Type*} (bc : Yc → Multiset Y2) (Over : Y2 → Yc → Prop)
    (huniq : ∀ y e e', Over y e → Over y e' → e = e') (hnodup : ∀ e, (bc e).Nodup)
    (hmem : ∀ e y, y ∈ bc e ↔ Over y e) (M₁ M₂ : Multiset Yc) (y : Y2) (n : ℕ) (hn : n ≠ 0)
    (h : M₁.bind bc = M₂.bind bc + n • {y}) : ∃ e, bc e = {y} := by
  classical
  -- `y` lies over a closed point `e` of `M₁`
  have hy : y ∈ M₁.bind bc := by
    rw [h]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_nsmul.mpr ⟨hn, Multiset.mem_singleton_self y⟩))
  obtain ⟨e, -, hye⟩ := Multiset.mem_bind.mp hy
  have hOe := (hmem e y).mp hye
  -- for `y'` over `e`, the multiplicity of `y'` in `M ⊗ ℚ₂` is that of `e` in `M`
  have hcount : ∀ y', Over y' e → ∀ M : Multiset Yc, (M.bind bc).count y' = M.count e := by
    intro y' hy' M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.count_cons]
      by_cases hx : x = e
      · subst hx
        rw [Multiset.count_eq_one_of_mem (hnodup x) ((hmem x y').mpr hy'), ite_eq_left rfl, add_comm]
      · have : y' ∉ bc x := fun hm => hx (huniq y' x e ((hmem x y').mp hm) hy')
        rw [Multiset.count_eq_zero_of_notMem this, ite_eq_right (Ne.symm hx), zero_add, add_zero]
  refine ⟨e, (Multiset.Nodup.ext (hnodup e) (Multiset.nodup_singleton y)).mpr fun y' => ?_⟩
  rw [Multiset.mem_singleton]
  constructor
  · intro hy'
    by_contra hne
    have h1 := congrArg (Multiset.count y) h
    have h2 := congrArg (Multiset.count y') h
    rw [Multiset.count_add, hcount y hOe, hcount y hOe, Multiset.count_nsmul,
      Multiset.count_singleton_self] at h1
    rw [Multiset.count_add, hcount y' ((hmem e y').mp hy'), hcount y' ((hmem e y').mp hy'),
      Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne] at h2
    omega
  · rintro rfl; exact hye

/-- **Track D's field `RelD53Inputs.onL`** (exactly its type, for `B.toData`) from the (M) fields `onL_pt`,
`desc`: `D = R + π^*y` over `ℚ₂` gives `π_*D = π_*R + 13y` (`π_*π^* = 13`), and `π_*D`, `π_*R` are rational,
so `[y]` is the base change of a closed point `e` of `Y` over `ℚ` (`descent`), of degree `deg y = 1`, and
`D = R + π^*e` as base change is injective. -/
theorem onL_of (B : RelDDataH FD) (Dd : DescData RD) (hD : DescLink Dd)
    (honL : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
      (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.OnL Rd xbar D →
        ∃ y : Dd.Y2, Dd.deg2 y = 1 ∧ D.bind Dd.bcX = Rd.bind Dd.bcX + Dd.pull2 y) :
    ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
      (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.toData.OnL Rd xbar D →
        ∃ E : Multiset (RD.Y 53 key53).Cl, (E.map (RD.Y 53 key53).deg).sum = 1 ∧
          D = Rd + E.bind RD.pull := by
  intro Rd hRd xbar D hdeg hOn
  obtain ⟨y, hy1, hDy⟩ := honL Rd hRd xbar D hdeg hOn
  have h13 : (D.bind Dd.pushQ).bind Dd.bc = (Rd.bind Dd.pushQ).bind Dd.bc + 13 • {y} := by
    have := congrArg (fun M => M.bind Dd.push2) hDy
    simp only [Multiset.add_bind, Multiset.bind_assoc, hD.push_bc, hD.push_pull] at this
    simpa only [Multiset.bind_assoc] using this
  obtain ⟨e, he⟩ := descent Dd.bc Dd.Over hD.over_unique hD.bc_nodup hD.mem_bc _ _ y 13
    (by norm_num) h13
  refine ⟨{e}, ?_, ?_⟩
  · rw [Multiset.map_singleton, Multiset.sum_singleton, hD.deg_bc, he, Multiset.map_singleton,
      Multiset.sum_singleton, hy1]
  · apply hD.bcX_inj
    rw [hDy, Multiset.add_bind, Multiset.singleton_bind, hD.pull_bc, he, Multiset.singleton_bind]

/-- The rank condition makes `(m̄_{lj}) : 𝔽₂^{20} → 𝔽₂^ι` injective (take `ξ = (0, η)`). -/
theorem mwbar_inj (I : RelD53InputsH RD R RC FD) (Rd : Multiset (X.Cl 53)) (hRd : ∀ c ∈ Rd, RC.IsRat c)
    (xbar : Multiset (F.Pt 53)) (hrank : RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red)) :
    ∀ η : Fin 20 → ZMod 2, (I.B.mwbar Rd xbar).mulVec η = 0 → η = 0 := by
  intro η hη
  apply I.rank_ker Rd hRd xbar hrank (0, η)
  funext l
  rw [I.tangent Rd hRd xbar hrank 0 η l]
  have := congrFun hη l
  simpa [Matrix.mulVec, dotProduct] using this

/-- **The choice of the `g_i` is possible** ("which is possible by the assumption on the tangent map"):
under the rank condition, `c̄ (m̄_{lj}) = 1`, i.e. `(m_{ij}(x̄))` is the identity matrix. -/
theorem cbar_spec (I : RelD53InputsH RD R RC FD) (Rd : Multiset (X.Cl 53)) (hRd : ∀ c ∈ Rd, RC.IsRat c)
    (xbar : Multiset (F.Pt 53)) (hrank : RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red)) :
    I.B.cbar Rd xbar * I.B.mwbar Rd xbar = 1 := by
  have hex := exists_left_inv (I.B.mwbar Rd xbar) (mwbar_inj I Rd hRd xbar hrank)
  rw [RelDDataH.cbar, dite_eq_left hex]
  exact hex.choose_spec

/-- **Track D's `RelD53Inputs`** (exactly the type of the former field `RelInputs10.relDIn`), from
`RelD53InputsH` and the premise at `key53` (`FIInputs10.premise53`). The data `B` are built with the `g_i`
chosen by `cbar`; `inj` is `hP.2`; `g_zero`, `expand`, `m_red`, `mbar_det` are proved. -/
noncomputable def toRelD53Inputs (hP : FD.Premise 53 key53) (I : RelD53InputsH RD R RC FD) :
    RelD53Inputs RD R RC where
  B := I.B.toData
  f_mem := fun D hD => by
    obtain ⟨x, hx, hxD⟩ := I.f_mem D hD
    exact AddSubgroup.mem_map.mpr ⟨x, AddMonoidHom.mem_ker.mpr hx, hxD⟩
  inj := by
    have hset : ((FD.pdeg 53 key53).ker.map (FD.t 53 key53) : Set (FD.Tgt 53 key53)) =
        FD.t 53 key53 '' FD.J 53 key53 := by
      rw [AddSubgroup.coe_map]
      rfl
    change Set.InjOn (FD.redT 53 key53) ((FD.pdeg 53 key53).ker.map (FD.t 53 key53) : Set _)
    rw [hset]
    exact hP.2
  red_f := I.red_f
  fF_zero := I.fF_zero
  onL_iff := I.onL_iff
  g_zero := fun Rd xbar i => by
    change ∑ l, I.B.cZ Rd xbar i l * I.B.w l 0 = 0
    simp [I.w_zero]
  expand := fun Rd hRd xbar D hdeg hred i => by
    change ∑ l, I.B.cZ Rd xbar i l * I.B.w l (I.B.f D) =
      ∑ j, (I.B.cZ Rd xbar * I.B.mw Rd xbar D) i j * I.B.v Rd xbar D j
    simp only [I.expand_w Rd hRd xbar D hdeg hred, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  m_red := fun Rd hRd xbar D hred => by
    change (I.B.cZ Rd xbar * I.B.mw Rd xbar D).map PadicInt.toZMod = I.B.cbar Rd xbar * I.B.mwbar Rd xbar
    rw [Matrix.map_mul, I.B.cZ_map, I.mw_red Rd hRd xbar D hred]
  mbar_det := fun Rd hRd xbar hrank => by
    change (I.B.cbar Rd xbar * I.B.mwbar Rd xbar).det ≠ 0
    rw [cbar_spec I Rd hRd xbar hrank, Matrix.det_one]
    exact one_ne_zero
  onL := onL_of I.B I.Dd I.desc I.onL_pt

/-- **The field `RelInputs9.relD`** (`lem:relD` at `(53, key53, 21, 1)`), exactly its type, from
`RelD53InputsH` and the premise at `key53`. -/
theorem relD53_ofH (hP : FD.Premise 53 key53) (I : RelD53InputsH RD R RC FD) : RelD53 RD R RC :=
  relD53_of (toRelD53Inputs hP I)

end RelD

end Paper57.Stage3.Final2.RelDH
