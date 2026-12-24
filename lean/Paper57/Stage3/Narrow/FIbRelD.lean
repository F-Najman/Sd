import Paper57.Stage3.Unify.FIRel
import Paper57.Stage3.Lemmas.FIMono

/-!
# Paper 57, Stage 3, track D: `lem:fi` b) and `lem:relD` from narrower inputs

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`:

> **`lem:fi`** […] suppose that `f = f_{t,d}` is a formal immersion at `x̄ ∈ X^{(d)}(𝔽₂)`. a) Let `W`
> be the ring of integers of a finite unramified extension of `ℚ₂`. If `D₁, D₂ ∈ X^{(d)}(W)` both
> reduce to `x̄` and `f(D₁) = f(D₂)`, then `D₁ = D₂`. b) Suppose that `t(J(ℚ))` is finite and that
> reduction modulo `2` is injective on it. If `D₁, D₂ ∈ X^{(d)}(ℚ)` both reduce to `x̄`, then
> `D₁ = D₂`. *Proof.* Part a) is a slight generalization of [DKSS, Lemma 4.2] […]. In b) the points
> `f(D₁), f(D₂) ∈ t(J(ℚ))` have the same reduction, so they are equal, and b) follows from a).

> **`lem:relD`** […] *Proof.* The point `f(D) ∈ t(J(ℚ))` reduces to `f(x̄) = 0`, as `x̄` lies on `L`.
> Hence `f(D) = 0`, and `lem:relative` applies with `S = X^{(d)}_W` and `Φ = f`.

This module separates the cited (or black-box) inputs from these arguments and proves the arguments:

* `fib_of (M : FIMonoInputs FD) (I : FIbInputs FD M.D)` has exactly the type of the field
  `FIInputs10.fib` (`∀ pk ∈ fiKeys, LemFIbAt FD pk.1 pk.2`, (E/O)). The (E) input is `lem:fi` a)
  (`[DKSS, Lemma 4.2]`, with an (M) identification of formal immersions), stated with the
  formal-immersion hypothesis as the surjectivity
  of the restriction map `r_x̄` of track B's `FIMonoInputs` (so the meaning of `FormalImm`, review A4
  S7, is the one fixed by `FIMonoInputs.formalImm_iff`); (M) `f_{t,d}` and its reduction.
* `relD53_of (I : RelD53Inputs RD R RC)` has exactly the type of the field `RelInputs10.relD`
  (`RelD53 RD R S.RC`, (E/O)). Inputs: the premise at `key53` ((E): reduction injective on
  `t(J₁(53)(ℚ))`), (E)+(M) `f` vanishes at `x̄` (`x̄ ∈ L`, `lem:torsion` c)), the (M) set-up of the
  proof of `lem:relative` (formal coordinates `v_1, …, v_{20}` cutting out `L`, functions `g_i` with
  `f^*g_i = Σ m_{ij} v_j`, chosen with `(m_{ij}(x̄))` invertible, which the rank condition allows), and
  (O)+(M) the description of `L = R + π^*Y^{(1)}` near `x̄` with the descent of `E` to `ℚ`. Proved: the
  last linear-algebra step of `lem:relative` at this key (`relative_of`: `det (m_{ij}(D))` is a unit of
  `ℤ₂` as its reduction is `det (m_{ij}(x̄)) ≠ 0`, so `f(D) = 0` forces `v(D) = 0`; the choice of the
  `g_i`, where the rank condition enters, is the (O)+(M) input `mbar_det`) and `lem:relD` (`relD53_of`).
-/

namespace Paper57.Stage3.Narrow.FIbRelD

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.FI Paper57.Stage2.Rel
  Paper57.Stage2.Global Paper57.Stage3.Unify Paper57.Stage3.Lemmas.FIMonoB

/-! ## `lem:fi` b) -/

section FIb

variable {X : X1Model} {F : F2Model}

/-- Data for `lem:fi` b): the class `[D] ∈ Pic(X_H)` of an effective divisor over `ℚ`, the class of
the base cusp `c₀`, and `f_{t,d}` on `X_H^{(d)}(𝔽₂)` (values in `J_H^ν(𝔽₂)`). -/
structure FIbData (FD : FIData X F) : Type 1 where
  /-- `D ↦ [D] ∈ Pic(X_H)` -/
  cls : {p k : ℕ} → Multiset (FD.Cl p k) → FD.Pic p k
  /-- the class of the base cusp `c₀` -/
  c0 : (p k : ℕ) → FD.Pic p k
  /-- `x̄ ↦ f_{t,d}(x̄) = t[x̄ - d c̄₀] ∈ J_H^ν(𝔽₂)` (`d = deg x̄`) -/
  fF : {p k : ℕ} → Multiset (FD.Pt p k) → FD.TgtF p k

namespace FIbData

variable {FD : FIData X F} (B : FIbData FD)

/-- `f_{t,d}(D) = t[D - d c₀]` for an effective divisor `D` over `ℚ` of degree `d = deg [D]`. -/
def f {p k : ℕ} (D : Multiset (FD.Cl p k)) : FD.Tgt p k :=
  FD.t p k (B.cls D - (FD.pdeg p k (B.cls D)) • B.c0 p k)

end FIbData

/-- The narrower inputs of `lem:fi` b), at the keys of `fiKeys`, for the restriction maps `MD` of
track B's `FIMonoData` (`r_x̄ : V → W_x̄`, `V = Σ t_i^* H⁰(J_{𝔽₂}, Ω¹)`, `W_x̄ = H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)`).
Categories: (E) external theorem with pinpoint, (M) model link. -/
structure FIbInputs (FD : FIData X F) (MD : FIMonoData FD) : Type 1 where
  /-- the data -/
  B : FIbData FD
  /-- (M) `c₀` is a rational cusp: `deg [c₀] = 1` -/
  c0_deg : ∀ pk ∈ fiKeys, FD.pdeg pk.1 pk.2 (B.c0 pk.1 pk.2) = 1
  /-- (M) reduction modulo `2` commutes with `f_{t,d}` (`f_{t,d}` is a morphism over `ℤ_{(2)}` to the
  Néron model of `J_H^ν`, `D` specialises to `D̄`, `c₀` to `c̄₀`) -/
  red_f : ∀ pk ∈ fiKeys, ∀ D : Multiset (FD.Cl pk.1 pk.2),
    FD.redT pk.1 pk.2 (B.f D) = B.fF (FD.redD D)
  /-- (E)+(M) **`lem:fi` a)** (`[DKSS, Lemma 4.2]`, which is already stated in this generality; the (M)
  part is the identification of DKSS's notion of formal immersion (Definition 4.1) with the surjectivity
  of the cotangent map, Stage 3 review of track D, should-fix 1), for `W = ℤ₂`, applied to the points of `X_H^{(d)}(ℤ₂)` given by
  `D₁, D₂ ∈ X_H^{(d)}(ℚ)` (`X_H^{(d)}` is proper over `ℤ_{(2)}`, and `X_H^{(d)}(ℚ) → X_H^{(d)}(ℚ₂)` is
  injective): if `f_{t,d}` is a formal immersion at `x̄` (the restriction `r_x̄` is surjective), `D₁`,
  `D₂` reduce to `x̄` and `f(D₁) = f(D₂)`, then `D₁ = D₂` -/
  fia : ∀ pk ∈ fiKeys, ∀ xbar : Multiset (FD.Pt pk.1 pk.2), Function.Surjective (MD.r xbar) →
    ∀ D₁ D₂ : Multiset (FD.Cl pk.1 pk.2), FD.redD D₁ = xbar → FD.redD D₂ = xbar →
      B.f D₁ = B.f D₂ → D₁ = D₂

/-- `f(D) ∈ t(J_H(ℚ))`. -/
theorem FIbData.f_mem {FD : FIData X F} (B : FIbData FD) {p k : ℕ} (h : FD.pdeg p k (B.c0 p k) = 1)
    (D : Multiset (FD.Cl p k)) : B.f D ∈ FD.t p k '' FD.J p k := by
  refine ⟨_, ?_, rfl⟩
  change FD.pdeg p k _ = 0
  rw [map_sub, map_zsmul, h, smul_eq_mul, mul_one, sub_self]

/-- **The field `FIInputs10.fib`** (`lem:fi` b) at the keys of `fiKeys`), exactly its type, from
track B's `FIMonoInputs` (the meaning of `FormalImm`) and `FIbInputs`. The paper's argument: `f(D₁)`,
`f(D₂) ∈ t(J(ℚ))` have the same reduction `f(x̄)`, so they are equal, and `lem:fi` a) applies. -/
theorem fib_of {FD : FIData X F} (M : FIMonoInputs FD) (I : FIbInputs FD M.D) :
    ∀ pk ∈ fiKeys, LemFIbAt FD pk.1 pk.2 := by
  intro pk hpk hpre xbar hfi D₁ D₂ h1 h2
  have hfeq : I.B.f D₁ = I.B.f D₂ := by
    apply hpre.2 (I.B.f_mem (I.c0_deg pk hpk) D₁) (I.B.f_mem (I.c0_deg pk hpk) D₂)
    rw [I.red_f pk hpk, I.red_f pk hpk, h1, h2]
  exact I.fia pk hpk xbar ((M.formalImm_iff xbar).mp hfi) D₁ D₂ h1 h2 hfeq

end FIb

/-! ## `lem:relD` at `(53, key53, 21, 1)` -/

section RelD

variable {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}

/-- Data for `lem:relD` at `(53, key53, 21, 1)` (`t = (⟨10⟩ - 1)A₃` on `J₁(53)`, `H' = ⟨10⟩`,
`π : X₁(53) → Y = X₁(53)/⟨10⟩`, `d = 21`, `r = 1`). -/
structure RelDData (X : X1Model) (F : F2Model) : Type 1 where
  /-- `J₁(53)^ν(ℚ)` (the target of `t`) -/
  Tgt : Type
  [grpTgt : AddCommGroup Tgt]
  /-- `J₁(53)^ν(𝔽₂)` -/
  TgtF : Type
  [grpTgtF : AddCommGroup TgtF]
  /-- reduction modulo `2` -/
  redT : Tgt →+ TgtF
  /-- `t(J₁(53)(ℚ)) ⊆ J₁(53)^ν(ℚ)` -/
  tJ : AddSubgroup Tgt
  /-- `f = f_{t,21}` on effective divisors of degree `21` over `ℚ`: `D ↦ t[D - 21c₀]` -/
  f : Multiset (X.Cl 53) → Tgt
  /-- `f_{𝔽₂}` on `X₁(53)^{(21)}(𝔽₂)` -/
  fF : Multiset (F.Pt 53) → TgtF
  /-- `OnL R x̄ D`: the point of `X₁(53)^{(21)}(ℤ₂)` given by `D` lies on `L = R + π^*Y^{(1)}`, the
  smooth closed formal subscheme of the formal completion of `X₁(53)^{(21)}_{ℤ₂}` at `x̄` -/
  OnL : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Prop
  /-- the formal coordinates `v_1, …, v_{20}` at `x̄` (`d - r = 21 - 1 = 20`) cutting out `L` (with
  `u_1` they form formal coordinates of `X₁(53)^{(21)}_{ℤ₂}` at `x̄`), evaluated at the point `D`
  (for `R`, `x̄`) -/
  v : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Fin 20 → ℤ_[2]
  /-- the functions `g_1, …, g_{20}` on `J₁(53)^ν` at `0` of the proof of `lem:relative`, on the
  points of `J₁(53)^ν(ℚ)` reducing to `0` (junk elsewhere) -/
  g : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Fin 20 → Tgt → ℤ_[2]
  /-- the matrix `(m_{ij})` with `f^*g_i = Σ_j m_{ij} v_j`, evaluated at the point `D` -/
  mm : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Multiset (X.Cl 53) → Matrix (Fin 20) (Fin 20) ℤ_[2]
  /-- the matrix `(m_{ij}(x̄))` over the residue field `𝔽₂` -/
  mbar : Multiset (X.Cl 53) → Multiset (F.Pt 53) → Matrix (Fin 20) (Fin 20) (ZMod 2)

attribute [instance] RelDData.grpTgt RelDData.grpTgtF

/-- The narrower inputs of `lem:relD` at `(53, key53, 21, 1)`, for the abstract data `RD` (with its
rank condition `RD.RankCond`), the reduction `R` and the rational cusps `RC`. Categories: (E) external
theorem, (O) original theory of the paper, (M) model link. -/
structure RelD53Inputs (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X) : Type 1 where
  /-- the data -/
  B : RelDData X F
  /-- (M) `f(D) = t[D - 21c₀] ∈ t(J₁(53)(ℚ))` for `D` of degree `21` over `ℚ` -/
  f_mem : ∀ D : Multiset (X.Cl 53), X.divDeg D = 21 → B.f D ∈ B.tJ
  /-- (E/O)+(F) the premise of `lem:relD` at `key53` (it duplicates `FIInputs10.premise53`, on data not
  linked to it): reduction modulo `2` is injective on `t(J₁(53)(ℚ))`
  (`(⟨10⟩ - 1)J₁(53)(ℚ)` is finite by `lem:finite`, `53` not being strange, so `t(J₁(53)(ℚ)) = 0` by
  `lem:torsion` b); review A5 checked the finiteness, `finite53.log`) -/
  inj : Set.InjOn B.redT B.tJ
  /-- (M) reduction modulo `2` commutes with `f` -/
  red_f : ∀ D : Multiset (X.Cl 53), B.redT (B.f D) = B.fF (D.bind R.red)
  /-- (E)+(M) `f` vanishes at `x̄`: the rank condition presupposes that `x̄` lies on
  `L_k = R̄ + π^*Y_k^{(1)}`, and `f` vanishes on `L`, as `t` kills `π^*J_Y` and
  `t[R + π^*E₀ - 21c₀] = A₃[(⟨10⟩ - 1)R - 21(⟨10⟩ - 1)c₀] = 0` for a rational cuspidal `R` (`lem:torsion`
  c); the paragraph after `lem:relD`) -/
  fF_zero : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → B.fF xbar = 0
  /-- (M) `L` is the zero locus of `v_1, …, v_{20}` (for points reducing to `x̄`) -/
  onL_iff : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), D.bind R.red = xbar → (B.OnL Rd xbar D ↔ B.v Rd xbar D = 0)
  /-- (M) the `g_i` vanish at `0` -/
  g_zero : ∀ (Rd : Multiset (X.Cl 53)) (xbar : Multiset (F.Pt 53)) (i : Fin 20), B.g Rd xbar i 0 = 0
  /-- (M) `f^*g_i` vanishes on `L` (`f` vanishes on `L`), so `f^*g_i = Σ_j m_{ij} v_j` in the completed
  local ring at `x̄`; evaluated at a point `D` reducing to `x̄` -/
  expand : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → D.bind R.red = xbar → ∀ i : Fin 20,
      B.g Rd xbar i (B.f D) = ∑ j, B.mm Rd xbar D i j * B.v Rd xbar D j
  /-- (M) `m_{ij}(D)` reduces to `m_{ij}(x̄)` -/
  m_red : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), D.bind R.red = xbar →
      (B.mm Rd xbar D).map PadicInt.toZMod = B.mbar Rd xbar
  /-- (O)+(M) (the only place where the rank condition is used) the choice of the `g_i` in the proof of
  `lem:relative`: the differentials of the `f^*g_i`
  at `x̄` are linearly independent, i.e. `(m_{ij}(x̄))` is invertible, "which is possible by the
  assumption on the tangent map" (the rank condition: the kernel of the tangent map of `f_{𝔽₂}` at `x̄`
  is the tangent space of `L_{𝔽₂}`) -/
  mbar_det : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ xbar : Multiset (F.Pt 53),
    RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red) → (B.mbar Rd xbar).det ≠ 0
  /-- (O)+(M) (contains the descent step of the proof of `prop:53`) a divisor `D` of degree `21` over `ℚ`
  on `L = R + π^*Y^{(1)}` is `R + π^*E` with `E` a point of
  `Y^{(1)}(ℤ₂)`, and `E` is defined over `ℚ` (`π^*E = D - R` is rational, so `π_*(D - R) = 13E` is;
  the proof of `prop:53`): an effective divisor of degree `1` of `Y` over `ℚ` -/
  onL : ∀ Rd : Multiset (X.Cl 53), (∀ c ∈ Rd, RC.IsRat c) → ∀ (xbar : Multiset (F.Pt 53))
    (D : Multiset (X.Cl 53)), X.divDeg D = 21 → B.OnL Rd xbar D →
      ∃ E : Multiset (RD.Y 53 key53).Cl, (E.map (RD.Y 53 key53).deg).sum = 1 ∧
        D = Rd + E.bind RD.pull

/-- **The last step of `lem:relative`** at `(53, key53, 21, 1)` (from the inputs, including the (O)+(M)
choice of the `g_i`, `mbar_det`): if the rank condition
holds at `x̄`, every `D` of degree `21` over `ℚ` reducing to `x̄` with `f(D) = 0` lies on `L`. The
paper's proof: `(m_{ij})` is invertible at `x̄` (`det` is non-zero modulo `2`), hence invertible over
`ℤ₂` at `D`; as `f(D) = 0`, `Σ_j m_{ij}(D) v_j(D) = g_i(0) = 0`, so `v(D) = 0`. -/
theorem relative_of {RD : RelData Q F} {R : RedModel X F} {RC : RatCusps X}
    (I : RelD53Inputs RD R RC) (Rd : Multiset (X.Cl 53)) (hRd : ∀ c ∈ Rd, RC.IsRat c)
    (xbar : Multiset (F.Pt 53)) (hrank : RD.RankCond 53 key53 21 1 xbar (Rd.bind R.red))
    (D : Multiset (X.Cl 53)) (hdeg : X.divDeg D = 21) (hred : D.bind R.red = xbar)
    (hf : I.B.f D = 0) : I.B.OnL Rd xbar D := by
  rw [I.onL_iff Rd hRd xbar D hred]
  set M := I.B.mm Rd xbar D
  -- `det M` is a unit of `ℤ₂`: its reduction modulo `2` is `det (m_{ij}(x̄)) ≠ 0`
  have hdet : IsUnit M.det := by
    have h1 : PadicInt.toZMod M.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, I.m_red Rd hRd xbar D hred]
      exact I.mbar_det Rd hRd xbar hrank
    by_contra hnu
    have hmem : M.det ∈ IsLocalRing.maximalIdeal ℤ_[2] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact h1 hmem
  -- `M v = 0`
  have hMv : M.mulVec (I.B.v Rd xbar D) = 0 := by
    funext i
    have := I.expand Rd hRd xbar D hdeg hred i
    rw [hf, I.g_zero] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact this.symm
  have hinv := Matrix.nonsing_inv_mul M hdet
  calc I.B.v Rd xbar D = (M⁻¹ * M).mulVec (I.B.v Rd xbar D) := by rw [hinv, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]

/-- **The field `RelInputs10.relD`** (`lem:relD` at `(53, key53, 21, 1)`, `RelD53`), exactly its
type, from `RelD53Inputs`. The paper's argument: `f(D) ∈ t(J(ℚ))` reduces to `f(x̄) = 0`, hence
`f(D) = 0`, and `lem:relative` applies (`relative_of`). -/
theorem relD53_of {RD : RelData Q F} {R : RedModel X F} {RC : RatCusps X}
    (I : RelD53Inputs RD R RC) : RelD53 RD R RC := by
  intro Rd hRd xbar hrank D hdeg hred
  have hf0 : I.B.f D = 0 := by
    apply I.inj (I.f_mem D hdeg) I.B.tJ.zero_mem
    rw [I.red_f, hred, I.fF_zero Rd hRd xbar hrank, map_zero]
  exact I.onL Rd hRd xbar D hdeg (relative_of I Rd hRd xbar hrank D hdeg hred hf0)

end RelD

end Paper57.Stage3.Narrow.FIbRelD
