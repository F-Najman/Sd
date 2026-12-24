import Paper57.Stage2.Global.Geom
import Paper57.Stage2.Sieve.Divisors
import Paper57.Stage3.Lemmas.StabGenAbs
import Paper57.Stage3.Lemmas.FrobPt
import Paper57.Stage3.Lemmas.Closed

/-!
# Paper 57, Stage 3, track B: `lem:Y73`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/06_exceptions.tex`, `lem:Y73`:

> Let `Y = X₁(73)/⟨2⟩`, where `⟨2⟩` has order `9`. Then every non-cuspidal point of `Y` has degree
> at least `3`.

This module proves the Stage 2 field `LemY.Y73` (`Paper57/Stage2/Rel/Core.lean`) on C's quotient
model `Q2 : X1Quot G` with `Q2.gH 73 = 2` (theorem `Y73_of`), from the structure `Y73Inputs Q2`
of narrower inputs, C's `X1GeomLink` (`lem:CM`) and `X1QuotLink` (M). The proof is the paper's:

1. **`Y` modulo `3`** (`fixed_small`): every closed point of `Y_{𝔽₃}` of degree `≤ 2` which is not
   an `𝔽₃`-rational cusp is fixed by the involution `s` induced by `⟨3⟩`. For an ordinary point
   this is excluded by the moduli description (`fd_valid`, as in `lem:subcover`), the Frobenius
   arithmetic of `gonality/verify_medium.py` line 183 (`traces(73, 9, 3) == set()`,
   `traces(73, 9, 9) == {0}`), **proved here by `decide`** (`frob3_check`, `frob9_check`), and the
   fact that the trace of an ordinary curve is prime to `3` (`ord_tr`). The moduli step itself is
   reduced to `FrobPt.Valid` ((M) moduli interpretation, (E) characteristic polynomial and degree
   form), whose conclusions `t² ≤ 4q`, `b² - tb + q ≡ 0` are proved (`FrobPt.Valid.arith`). For a supersingular point
   it is `Φ² = ⟨3⟩` (`[NajmanBounds, Lemma 3.2]`, `ss_frob`), and for a non-rational cusp it is
   `Φ = ⟨3⟩^{±1}` (`cusp_frob`).
2. **`lem:stabgen`** with `G = ⟨s⟩ ≅ ℤˣ`, `ℓ = 3`, `k = 1`, `α = s - 1` (`stab_noncusp`, from the
   abstract `stabgen_abs` of `StabGenAbs.lean`): for a non-cuspidal closed point `B` of degree
   `r ≤ 2`, its reduction is `s`-fixed up to the reduction of a rational cuspidal divisor `C` of
   degree `≤ r`, and `gon_ℚ Y ≥ 5328/1080 > 4 ≥ r + deg C`, so `sB + C = B + sC` and `sB = B`.
3. **`lem:CM`** (`free_noncusp`): a geometric point of `Y` of degree `≤ 2` fixed by `s` lies below
   a point of `X₁(73)` of degree `≤ 18` fixed by `⟨3 · 2^{8k}⟩ ≠ ⟨±1⟩`, contradicting
   `X1GeomLink.cm_bound` (`18 < (73 - 1)/3`).
4. **Mazur**: so `s` acts freely on the geometric points of `B`, `B` is one `s`-orbit, and its image
   on `X₀(73)` is a non-cuspidal rational point, which does not exist (`mazur73`).

The finite arithmetic (orders, the traces, `5328 > 4 · 1080`) is proved by `decide`/`norm_num`, and
`lem:closed` on `Y` by `Closed.closed_abs` from function field facts ((M) and (E)).
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Lemmas.Y73

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage3.Lemmas

/-! ## The finite arithmetic (kernel) -/

set_option maxRecDepth 100000 in
/-- `gonality/verify_medium.py` line 183, `traces(73, 9, 3) == set()`: for `q = 3` there are no
`b ∈ H̃` (`b^{18} ≡ 1 (mod 73)`, the preimage of `⟨2⟩` in the cyclic group `(ℤ/73)^×`) and
`t = i - 3` with `|t| ≤ 3` (i.e. `t² ≤ 12`) such that `b² - t b + 3 ≡ 0 (mod 73)`. -/
theorem frob3_check : ∀ b : ℕ, b < 73 → b ^ 18 % 73 = 1 → ∀ i : ℕ, i < 7 →
    ((b : ℤ) ^ 2 - ((i : ℤ) - 3) * b + 3) % 73 ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
/-- `gonality/verify_medium.py` line 183, `traces(73, 9, 9) == {0}`: for `q = 9` and `b ∈ H̃`, the
only `t = i - 6` with `|t| ≤ 6` and `b² - t b + 9 ≡ 0 (mod 73)` is `t = 0`. -/
theorem frob9_check : ∀ b : ℕ, b < 73 → b ^ 18 % 73 = 1 → ∀ i : ℕ, i < 13 →
    ((b : ℤ) ^ 2 - ((i : ℤ) - 6) * b + 9) % 73 = 0 → i = 6 := by
  decide

set_option maxRecDepth 100000 in
/-- `H̃ = {b : b^{18} ≡ 1 (mod 73)}` is the preimage `±⟨2⟩` of `⟨2⟩ ⊆ Δ(73)` (documentation of the
convention of `fd_valid`; `verify_medium.py` line 110 uses the same description). -/
theorem Htilde_check : ∀ b : ℕ, b < 73 → (b ^ 18 % 73 = 1 ↔
    ∃ k < 9, b = 2 ^ k % 73 ∨ b + 2 ^ k % 73 = 73) := by
  decide

/-- `3 · 2^j ≢ ±1 (mod 73)` for `j < 9`: `⟨3⟩ ∉ ⟨2⟩` in `Δ(73)`. -/
theorem three_not_in_H_check : ∀ j < 9, (3 * 2 ^ j) % 73 ≠ 1 ∧ (3 * 2 ^ j) % 73 ≠ 72 := by
  decide

/-- `⟨2⟩` has order `9` and `⟨3⟩` has order `6` in `Δ(73)`, and `⟨3⟩² = ⟨9⟩ ∈ ⟨2⟩` (`9^9 ≡ -1`)
(`verify_medium.py` line 184). -/
theorem orders_check : ordDelta 73 2 = 9 ∧ ordDelta 73 3 = 6 ∧ 9 ^ 9 % 73 = 72 := by decide

/-- `73` is not strange (`[DSt, Table 2]`, transcribed in Stage 1's `strangeRaw`), as used for the
input `finite` (`lem:finite`). -/
theorem not_strange_73 : (strangeRaw.lookup 73).getD [] = [] := by decide

/-- `gon_ℚ Y ≥ 5328/1080 > 4` (`verify_medium.py` line 184, `gon(73, 9) > 4`), and
`2 · 9 < (73 - 1)/3`. -/
theorem gon_check : 4 * (120 * 9) < 73 ^ 2 - 1 ∧ 2 * 9 < (73 - 1) / 3 := by decide

theorem no_trace_q3 {b : ℕ} (hb : b < 73) (hbH : b ^ 18 % 73 = 1) {t : ℤ}
    (ht : t ^ 2 ≤ 4 * 3 ^ 1) : ((b : ℤ) ^ 2 - t * b + 3 ^ 1) % 73 ≠ 0 := by
  have h3 : -3 ≤ t ∧ t ≤ 3 := by constructor <;> nlinarith
  have := frob3_check b hb hbH (t + 3).toNat (by omega)
  rw [show ((t + 3).toNat : ℤ) - 3 = t by omega] at this
  simpa using this

theorem trace_q9 {b : ℕ} (hb : b < 73) (hbH : b ^ 18 % 73 = 1) {t : ℤ}
    (ht : t ^ 2 ≤ 4 * 3 ^ 2) (h : ((b : ℤ) ^ 2 - t * b + 3 ^ 2) % 73 = 0) : t = 0 := by
  have h6 : -6 ≤ t ∧ t ≤ 6 := by constructor <;> nlinarith
  have := frob9_check b hb hbH (t + 6).toNat (by omega)
    (by rw [show ((t + 6).toNat : ℤ) - 6 = t by omega]; simpa using h)
  omega

theorem pow_mod_nine (j : ℕ) : 2 ^ j % 73 = 2 ^ (j % 9) % 73 := by
  conv_lhs => rw [← Nat.div_add_mod j 9, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem three_not_in_H (j : ℕ) : ¬ ((2 ^ j * 3) % 73 = 1 ∨ (2 ^ j * 3) % 73 = 73 - 1) := by
  have h := three_not_in_H_check (j % 9) (Nat.mod_lt _ (by norm_num))
  have e : (2 ^ j * 3) % 73 = (3 * 2 ^ (j % 9)) % 73 := by
    rw [Nat.mul_mod, pow_mod_nine, ← Nat.mul_mod, mul_comm]
  rw [e]
  omega

/-! ## The data and the inputs -/

/-- Abstract data for `lem:Y73`, on `Y = Q2.XH 73` (C's `X_H` with `H = ⟨2⟩`): the involution
`s`, divisor classes on `Y` over `ℚ`, the gonality, and `Y` modulo `3` (closed points, their kind,
divisor classes, reduction, geometric points over `𝔽̄₃` with the `3`-power Frobenius, and the trace
of the endomorphism attached to an ordinary point, as `FrobPt` data). -/
structure Y73Data {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the involution `s` of `Y` induced by `⟨3⟩`, on closed points -/
  s : (Q2.XH 73).Cl → (Q2.XH 73).Cl
  /-- `s` on geometric points of `Y` -/
  sg : (Q2.XH 73).Pt → (Q2.XH 73).Pt
  /-- divisor classes on `Y` over `ℚ` -/
  Pic : Type
  [grp : AddCommGroup Pic]
  /-- the class of a closed point of `Y` -/
  cls : (Q2.XH 73).Cl → Pic
  /-- the degree of a class -/
  pdeg : Pic →+ ℤ
  /-- `s` on classes -/
  sP : Pic →+ Pic
  /-- `gon_ℚ Y` -/
  gon : ℕ
  /-- closed points of `Y_{𝔽₃}` (the special fibre of the smooth model over `ℤ_{(3)}`) -/
  Pt3 : Type
  /-- their degree over `𝔽₃` -/
  deg3 : Pt3 → ℕ
  /-- their kind (ordinary, supersingular, `𝔽₃`-rational cusp, other cusp) -/
  kind3 : Pt3 → FKind
  /-- `s` on closed points of `Y_{𝔽₃}` -/
  s3 : Pt3 → Pt3
  /-- reduction modulo `3` of a closed point of `Y` (an effective divisor of `Y_{𝔽₃}`) -/
  red3 : (Q2.XH 73).Cl → Multiset Pt3
  /-- divisor classes of `Y_{𝔽₃}` -/
  Pic3 : Type
  [grp3 : AddCommGroup Pic3]
  /-- the class of a closed point of `Y_{𝔽₃}` -/
  cls3 : Pt3 → Pic3
  /-- reduction modulo `3` of classes -/
  redP : Pic →+ Pic3
  /-- geometric points of `Y_{𝔽₃}` (over `𝔽̄₃`) -/
  Geo3 : Type
  /-- the closed point below a geometric point -/
  cl3 : Geo3 → Pt3
  /-- the `3`-power Frobenius `Φ` on geometric points -/
  frob : Geo3 → Geo3
  /-- `s` on geometric points of `Y_{𝔽₃}` -/
  sg3 : Geo3 → Geo3
  /-- for an ordinary closed point `z` of degree `j`, the moduli data `(E(𝔽̄_q), P, ψ = εΦ, b, t)`
  over `𝔽_q`, `q = 3^j` (see `FrobPt`, `FrobPt.Valid`); junk elsewhere -/
  fd : Pt3 → FrobPt
  /-- `ℚ(Y)^×` (for `lem:closed`) -/
  Fn : Type
  /-- `ord_y f` -/
  ord : Fn → (Q2.XH 73).Cl → ℤ
  /-- the polar divisor of `f` -/
  pole : Fn → Multiset (Q2.XH 73).Cl
  /-- the degree of `f : Y → ℙ¹` -/
  fdeg : Fn → ℕ
  /-- `f` is constant -/
  IsConst : Fn → Prop

attribute [instance] Y73Data.grp Y73Data.grp3

/-- `Y` with its function field, as a `Closed.FnCurve`. -/
abbrev Y73Data.fnCurve {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (D : Y73Data Q2) :
    Closed.FnCurve :=
  ⟨(Q2.XH 73).Cl, (Q2.XH 73).deg, D.Fn, D.ord, D.pole, D.fdeg, D.IsConst⟩

open Classical in
/-- The narrower inputs of `lem:Y73`, over C's quotient model `Q2` (with `Q2.gH 73 = 2`). Categories:
(E) external theorem, (O) original theory of the paper, (M) model comparison. -/
structure Y73Inputs {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Type 1 where
  /-- the data -/
  D : Y73Data Q2
  /-- (M) `s` on geometric points lies over `s` on closed points -/
  s_cl : ∀ y, (Q2.XH 73).cl (D.sg y) = D.s ((Q2.XH 73).cl y)
  /-- (M) `s` is induced by `⟨3⟩`: `s ∘ π = π ∘ ⟨3⟩` on geometric points (`π : X₁(73) → Y`) -/
  s_piH : ∀ x : G.Pt 73, D.sg (Q2.piHg 73 x) = Q2.piHg 73 (G.gdia 3 x)
  /-- (M) `π : X₁(73) → Y` is surjective on geometric points -/
  piHg_surj : ∀ y : (Q2.XH 73).Pt, ∃ x, Q2.piHg 73 x = y
  /-- (M) `Y → X₀(73)` composed with `π` is `X₁(73) → X₀(73)` -/
  rho_pi : ∀ x : G.Pt 73, (Q2.rhoH 73).fg (Q2.piHg 73 x) = (Q2.pi0 73).fg x
  /-- (M) `π` maps cusps to cusps -/
  piH_cusp : ∀ x : X.Cl 73, X.IsCusp x → (Q2.XH 73).IsCusp (Q2.piH 73 x)
  /-- (M) `s` maps cusps to cusps -/
  s_cusp : ∀ y, (Q2.XH 73).IsCusp y → (Q2.XH 73).IsCusp (D.s y)
  /-- (M) `s` preserves degrees -/
  s_deg : ∀ y, (Q2.XH 73).deg (D.s y) = (Q2.XH 73).deg y
  /-- (M) `s` is an involution (`⟨3⟩² = ⟨9⟩ ∈ ⟨2⟩`, `orders_check`) -/
  s_inv : ∀ y, D.s (D.s y) = y
  /-- (M) the class of a closed point has degree its degree -/
  pdeg_cls : ∀ y, D.pdeg (D.cls y) = (Q2.XH 73).deg y
  /-- (M) `s` on classes is induced by `s` on points -/
  cls_s : ∀ y, D.cls (D.s y) = D.sP (D.cls y)
  /-- (O) `lem:finite` (the paper's lemma, not derived from Stage 2's `lem_finite_gen`), with (E)
  ingredients Kato `[kato, Corollary 14.3]` and `[DSt, Table 2]` (`73` is not strange), for
  `H = ⟨2⟩` and `h = ⟨3⟩` at `p = 73`: `(s - 1) J_Y(ℚ)` is finite (Stage 3 review of track B,
  should-fix 1) -/
  finite : ((fun c => D.sP c - c) '' {c | D.pdeg c = 0}).Finite
  /-- (E) `lem:torsion` a) for `ℓ = 3` (`[katz, Appendix]`; `Y` has good reduction at `3`):
  reduction modulo `3` is injective on `J_Y(ℚ)_tors` -/
  red_inj : ∀ c, D.pdeg c = 0 → IsOfFinAddOrder c → D.redP c = 0 → c = 0
  /-- (M), (E) the function field facts of `lem:closed` on `Y` (see `Closed.FnCurve.Link`: constants
  have no zeros or poles, the polar divisor, `deg f = deg (div f)_∞` (E), and `gon = gon_ℚ Y` is the
  minimal degree of a non-constant function); `lem:closed` itself is proved (`Closed.closed_abs`) -/
  fn_link : D.fnCurve.Link D.gon
  /-- (M) equal classes of effective divisors over `ℚ` are linearly equivalent over `ℚ` (`Y` has a
  rational point, a rational cusp) -/
  lin_equiv : ∀ D₁ D₂ : Multiset (Q2.XH 73).Cl, (D₁.map D.cls).sum = (D₂.map D.cls).sum →
    ∃ f : D.Fn, ∀ x, D.ord f x = (D₁.count x : ℤ) - D₂.count x
  /-- (E) `prop:gonality` a) (`[NajmanBounds, Theorem 1.2]`, a bound for `gon_ℂ`, and
  `gon_ℚ ≥ gon_ℂ`): `gon_ℚ Y ≥ (73² - 1)/(120 · 9)` -/
  gon_bound : 73 ^ 2 - 1 ≤ 120 * 9 * D.gon
  /-- (E) Mazur `[mazur78, Theorem 1]`: `X₀(73)` has no non-cuspidal rational point -/
  mazur73 : ¬ (Q2.X0 73).HasNoncuspRational
  /-- (M) closed points of `Y_{𝔽₃}` have positive degree -/
  deg3_pos : ∀ z, 0 < D.deg3 z
  /-- (M) reduction preserves degree -/
  red_deg : ∀ y, ((D.red3 y).map D.deg3).sum = (Q2.XH 73).deg y
  /-- (M) reduction commutes with `s` (`s` extends to the smooth model over `ℤ_{(3)}`) -/
  red_s : ∀ y, D.red3 (D.s y) = (D.red3 y).map D.s3
  /-- (M) the reduction of the class of `y` is the class of its reduction -/
  redP_cls : ∀ y, D.redP (D.cls y) = ((D.red3 y).map D.cls3).sum
  /-- (M) every `𝔽₃`-rational cusp of `Y_{𝔽₃}` is the reduction of a rational cusp of `Y` -/
  lift_rat : ∀ z, D.kind3 z = FKind.ratCusp →
    ∃ c, (Q2.XH 73).IsCusp c ∧ (Q2.XH 73).deg c = 1 ∧ D.red3 c = {z}
  /-- (M) every closed point of `Y_{𝔽₃}` has a geometric point -/
  cl3_surj : ∀ z, ∃ g, D.cl3 g = z
  /-- (M) `Φ` preserves the closed point below a geometric point -/
  cl3_frob : ∀ g, D.cl3 (D.frob g) = D.cl3 g
  /-- (M) a geometric point of a closed point of degree `j` is defined over `𝔽_{3^j}` -/
  frob_deg : ∀ g, D.frob^[D.deg3 (D.cl3 g)] g = g
  /-- (M) `s` on geometric points of `Y_{𝔽₃}` lies over `s` on closed points -/
  s3_cl : ∀ g, D.cl3 (D.sg3 g) = D.s3 (D.cl3 g)
  /-- (M) moduli interpretation and (E) the characteristic polynomial and degree form of `ψ`, as in
  `lem:subcover` (see `FrobPt.Valid`, with `p = 73`, `#H = 9`, so `H̃ = {b : b^{18} ≡ 1 (mod 73)}`,
  the preimage of `⟨2⟩`, `Htilde_check`), for the ordinary closed points of `Y_{𝔽₃}` (the only
  ones where it is used): an ordinary closed point `z` of degree `j` gives `E/𝔽_q`, `q = 3^j`, with
  `P` of order `73` and `(E, Φ(P)) ≅ (E, bP)`, `b ∈ H̃`, i.e. `ψ(P) = bP` for `ψ = εΦ` of degree
  `q` and trace `t` -/
  fd_valid : ∀ z, D.kind3 z = FKind.ordinary → (D.fd z).Valid 73 9 (3 ^ D.deg3 z)
  /-- (E) for an ordinary `E/𝔽_q` in characteristic `3`: `Aut(E) = {±1}` (`j(E) ≠ 0 = 1728`, as
  `j = 0 = 1728` is supersingular in characteristic `3`; `[Silverman, Theorem III.10.1,
  Example V.4.5]`), so `ψ = ±Φ`, and the trace of Frobenius of an ordinary curve is prime to `3`
  (`[Silverman, Exercise 5.10 a)]`): `3 ∤ t` -/
  ord_tr : ∀ z, D.kind3 z = FKind.ordinary → ¬ (3 : ℤ) ∣ (D.fd z).t
  /-- (E) `[NajmanBounds, Lemma 3.2]`: `Φ² = ⟨3⟩` on the supersingular points of `X₁(73)` modulo
  `3`, hence (M) `Φ² = s` on the supersingular geometric points of `Y_{𝔽₃}` -/
  ss_frob : ∀ g, D.kind3 (D.cl3 g) = FKind.supersingular → D.frob (D.frob g) = D.sg3 g
  /-- (O; stated without citation in the proof of `lem:Y73`; a fact about the Galois action on the
  cusps, not a model comparison) the non-rational cusps of `X₁(73)` form one `Δ(73)`-orbit, on which
  the Frobenius at `3` acts as `⟨3⟩^{±1}`; on `Y_{𝔽₃}` this is `Φ = s^{±1} = s` -/
  cusp_frob : ∀ g, D.kind3 (D.cl3 g) = FKind.nonRatCusp → D.frob g = D.sg3 g

/-! ## Step 1: `Y` modulo `3` -/

section Step1

variable {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : Y73Inputs Q2)

/-- Every closed point of `Y_{𝔽₃}` of degree `≤ 2` which is not an `𝔽₃`-rational cusp is fixed by
`s`. -/
theorem fixed_small (z : I.D.Pt3) (hk : I.D.kind3 z ≠ FKind.ratCusp) (hd : I.D.deg3 z ≤ 2) :
    I.D.s3 z = z := by
  obtain ⟨g, rfl⟩ := I.cl3_surj z
  have hpos := I.deg3_pos (I.D.cl3 g)
  have h12 : I.D.deg3 (I.D.cl3 g) = 1 ∨ I.D.deg3 (I.D.cl3 g) = 2 := by omega
  have hfix2 : I.D.frob (I.D.frob g) = g := by
    have h := I.frob_deg g
    rcases h12 with h1 | h2
    · rw [h1, Function.iterate_one] at h; rw [h, h]
    · rwa [h2, Function.iterate_succ_apply, Function.iterate_one] at h
  rcases hkind : I.D.kind3 (I.D.cl3 g) with _ | _ | _ | _
  · -- ordinary: excluded by the Frobenius arithmetic
    exfalso
    have hv := I.fd_valid _ hkind
    obtain ⟨ht, hdiv⟩ := hv.arith
    have hb := hv.b_lt
    have hbH : (I.D.fd (I.D.cl3 g)).b ^ 18 % 73 = 1 := hv.b_mem
    have h3 := I.ord_tr _ hkind
    rcases h12 with h1 | h2
    · rw [h1] at ht hdiv
      exact no_trace_q3 hb hbH (by exact_mod_cast ht) (by exact_mod_cast hdiv)
    · rw [h2] at ht hdiv
      have := trace_q9 hb hbH (by exact_mod_cast ht) (by exact_mod_cast hdiv)
      rw [this] at h3
      exact h3 (dvd_zero 3)
  · -- supersingular: `Φ² = s`
    rw [← I.s3_cl, ← I.ss_frob g hkind, hfix2]
  · exact absurd hkind hk
  · -- a non-rational cusp: `Φ = s`
    rw [← I.s3_cl, ← I.cusp_frob g hkind, I.cl3_frob]

/-- Every effective divisor of `Y_{𝔽₃}` supported on the `𝔽₃`-rational cusps is the reduction of
a divisor of rational cusps of `Y`. -/
theorem exists_lift : ∀ Z : Multiset I.D.Pt3, (∀ z ∈ Z, I.D.kind3 z = FKind.ratCusp) →
    ∃ C : Multiset (Q2.XH 73).Cl, (∀ c ∈ C, (Q2.XH 73).IsCusp c ∧ (Q2.XH 73).deg c = 1) ∧
      C.bind I.D.red3 = Z := by
  intro Z
  induction Z using Multiset.induction_on with
  | empty => intro _; exact ⟨0, by simp, by simp⟩
  | cons z Z ih =>
    intro hZ
    obtain ⟨C, hC, hCZ⟩ := ih (fun z' hz' => hZ z' (Multiset.mem_cons_of_mem hz'))
    obtain ⟨c, hc, hc1, hcz⟩ := I.lift_rat z (hZ z (Multiset.mem_cons_self z Z))
    refine ⟨c ::ₘ C, ?_, ?_⟩
    · intro c' hc'
      rcases Multiset.mem_cons.mp hc' with rfl | h
      · exact ⟨hc, hc1⟩
      · exact hC c' h
    · rw [Multiset.cons_bind, hcz, hCZ]; rfl

theorem divDeg3_bind (M : Multiset (Q2.XH 73).Cl) :
    ((M.bind I.D.red3).map I.D.deg3).sum = (M.map (Q2.XH 73).deg).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y M ih => rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, I.red_deg,
      Multiset.map_cons, Multiset.sum_cons]

theorem bind_map_s (M : Multiset (Q2.XH 73).Cl) :
    (M.map I.D.s).bind I.D.red3 = (M.bind I.D.red3).map I.D.s3 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y M ih => rw [Multiset.map_cons, Multiset.cons_bind, Multiset.cons_bind, ih, I.red_s,
      Multiset.map_add]

end Step1

/-! ## Step 2: `lem:stabgen` with `G = ⟨s⟩`, `ℓ = 3` -/

section Step2

variable {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : Y73Inputs Q2)

/-- `Y` as a `DivCurve`. -/
abbrev curveY : DivCurve := ⟨(Q2.XH 73).Cl, (Q2.XH 73).deg, I.D.Pic, I.D.cls, I.D.pdeg⟩

/-- Reduction modulo `3` as a `DivRed`. -/
abbrev redY : DivRed (curveY I) := ⟨I.D.Pt3, I.D.Pic3, I.D.cls3, I.D.red3, I.D.redP⟩

/-- The action of `⟨s⟩ ≅ ℤˣ`. -/
abbrev actY : DivAction (curveY I) ℤˣ :=
  ⟨fun u y => if u = 1 then y else I.D.s y, fun u => if u = 1 then AddMonoidHom.id _ else I.D.sP⟩

theorem neg_one_ne : (-1 : ℤˣ) ≠ 1 := by decide

theorem curveY_link : (curveY I).Link := ⟨I.pdeg_cls⟩

theorem redY_link : (redY I).Link := ⟨I.redP_cls⟩

@[simp] theorem actY_act_one (y : (curveY I).Cl) : (actY I).act 1 y = y := by simp
@[simp] theorem actY_act_neg (y : (curveY I).Cl) : (actY I).act (-1) y = I.D.s y := by
  simp
@[simp] theorem actY_actP_one : (actY I).actP 1 = AddMonoidHom.id _ := by simp
@[simp] theorem actY_actP_neg : (actY I).actP (-1) = I.D.sP := by simp

theorem actY_link : (actY I).Link := by
  have hnn : (-1 : ℤˣ) * -1 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro g h y
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
    · rw [one_mul, actY_act_one, actY_act_one]
    · rw [one_mul, actY_act_one]
    · rw [mul_one, actY_act_one]
    · rw [hnn, actY_act_one, actY_act_neg, actY_act_neg, I.s_inv]
  · intro g y
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [actY_act_one]
    · rw [actY_act_neg]; exact I.s_deg y
  · intro g y
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [actY_act_one, actY_actP_one]; rfl
    · rw [actY_act_neg, actY_actP_neg]; exact I.cls_s y

/-- **`lem:stabgen` step of `lem:Y73`**: a non-cuspidal closed point `B` of `Y` of degree `≤ 2`
is fixed by `s`. -/
theorem stab_noncusp (y : (Q2.XH 73).Cl) (hnc : ¬ (Q2.XH 73).IsCusp y)
    (hd : (Q2.XH 73).deg y ≤ 2) : I.D.s y = y := by
  classical
  -- the decomposition of the reduction
  set Zr := (I.D.red3 y).filter (fun z => I.D.kind3 z = FKind.ratCusp) with hZr
  set Zf := (I.D.red3 y).filter (fun z => ¬ I.D.kind3 z = FKind.ratCusp) with hZf
  have hsplit : I.D.red3 y = Zr + Zf := (Multiset.filter_add_not _ _).symm
  have hdeg : ((I.D.red3 y).map I.D.deg3).sum = (Q2.XH 73).deg y := I.red_deg y
  have hZf_fix : Zf.map I.D.s3 = Zf := by
    conv_rhs => rw [← Multiset.map_id Zf]
    refine Multiset.map_congr rfl fun z hz => ?_
    have hz' := Multiset.mem_filter.mp hz
    have hle : I.D.deg3 z ≤ ((I.D.red3 y).map I.D.deg3).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hz'.1)
    exact fixed_small I z hz'.2 (by omega)
  obtain ⟨C, hC, hCZ⟩ := exists_lift I Zr (fun z hz => (Multiset.mem_filter.mp hz).2)
  have hCdeg : (C.map (Q2.XH 73).deg).sum ≤ 2 := by
    rw [← divDeg3_bind I, hCZ]
    have h1 : ((I.D.red3 y).map I.D.deg3).sum = (Zr.map I.D.deg3).sum + (Zf.map I.D.deg3).sum := by
      rw [hsplit, Multiset.map_add, Multiset.sum_add]
    omega
  -- `lem:stabgen` with `gs = [-1]` (`s`), `gs' = [1]`
  have hgon : 4 < I.D.gon := by have := I.gon_bound; omega
  have key := stabgen_abs (curveY_link I) (actY_link I) (redY_link I)
    (fun c hc htor h0 => I.red_inj c hc htor h0) (gon := I.D.gon)
    (fun D₁ D₂ h1 h2 h3 => by
      obtain ⟨f, hf⟩ := I.lin_equiv D₁ D₂ h2
      exact Closed.closed_abs I.fn_link D₁ D₂ f hf (by
        change (D₂.map (Q2.XH 73).deg).sum < I.D.gon
        change (D₁.map (Q2.XH 73).deg).sum = (D₂.map (Q2.XH 73).deg).sum at h1
        change (D₁.map (Q2.XH 73).deg).sum < I.D.gon at h3
        omega)) (gs := [-1]) (gs' := [1]) rfl
    (by
      have e : ⇑((actY I).alpha [-1] [1]) = fun c => I.D.sP c - c := by
        funext c
        simp [DivAction.alpha, DivAction.sumP]
      rw [e]; exact I.finite)
    ({y} : Multiset (Q2.XH 73).Cl) C
    (by
      congr 1
      simp only [DivAction.actD_cons, DivAction.actD_nil, add_zero, Multiset.map_singleton]
      simp only [neg_one_ne, ite_false, ite_true, Multiset.map_id']
      rw [Multiset.add_bind, Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind,
        I.red_s, bind_map_s I, hCZ, hsplit, Multiset.map_add, hZf_fix]
      abel)
    (by
      simp only [List.length_singleton, one_mul]
      change (Q2.XH 73).deg y + (C.map (Q2.XH 73).deg).sum < I.D.gon
      omega)
  simp only [DivAction.actD_cons, DivAction.actD_nil, add_zero, Multiset.map_singleton, actY,
    neg_one_ne, ite_false, ite_true, Multiset.map_id'] at key
  have hy : y ∈ ({I.D.s y} : Multiset _) + C := by rw [key]; simp
  rcases Multiset.mem_add.mp hy with h | h
  · exact (Multiset.mem_singleton.mp h).symm
  · exact absurd (hC y h).1 hnc

end Step2

/-! ## Step 3: `lem:CM` -/

section Step3

variable {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (I : Y73Inputs Q2)

theorem p73 : (73 : ℕ).Prime := by norm_num

include I in
/-- A closed point of `X₁(73)` above a geometric point of `Y` of degree `n` has degree `≤ 9n`: the
fibres of `π` on geometric points are `⟨2⟩`-orbits, of length `≤ 9`. -/
theorem deg_le_nine (hG : X1GeomLink G) (hQ : X1QuotLink Q2) (gH2 : Q2.gH 73 = 2) (x : G.Pt 73) :
    X.deg (G.cl x) ≤ 9 * (Q2.XH 73).deg ((Q2.XH 73).cl (Q2.piHg 73 x)) := by
  classical
  have hp := p73
  have h5 : 5 ≤ 73 := by norm_num
  have hYV := hQ.XH_valid hp h5
  have hV := hG.curve_valid hp h5
  have hpi := hQ.piH_valid hp h5
  set y := (Q2.XH 73).cl (Q2.piHg 73 x) with hy
  have hfinY := hYV.finite_fibre y
  set T := hfinY.toFinset with hT
  choose pre hpre using I.piHg_surj
  set S := T.biUnion (fun g' => (Finset.range 9).image (fun k => (G.gdia 2)^[k] (pre g'))) with hS
  have hper : ∀ w : G.Pt 73, Function.IsPeriodicPt (G.gdia 2) 9 w := by
    intro w
    change (G.gdia 2)^[9] w = w
    rw [hG.gdia_iterate hp h5 (by norm_num) w 9]
    exact hG.gdia_pm1 hp h5 _ w (Or.inl (by norm_num))
  have hclz : ∀ z : G.Pt 73, (Q2.XH 73).cl (Q2.piHg 73 z) = Q2.piH 73 (G.cl z) := fun z =>
    hpi.cl_fg z
  have hsub : (G.curve 73).fibre (G.cl x) ⊆ ↑S := by
    intro z hz
    change G.cl z = G.cl x at hz
    have hzT : Q2.piHg 73 z ∈ T := by
      rw [hT, Set.Finite.mem_toFinset, GCurve.mem_fibre, hy, hclz, hclz, hz]
    obtain ⟨k, hk⟩ := (hQ.piH_orbit hp h5 (pre (Q2.piHg 73 z)) z).mp (hpre _)
    rw [gH2] at hk
    rw [hS, Finset.coe_biUnion]
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨Q2.piHg 73 z, hzT, k % 9, Nat.mod_lt _ (by norm_num),
      ((hper _).iterate_mod_apply k).trans hk.symm⟩
  have h1 : X.deg (G.cl x) ≤ S.card := by
    have e : X.deg (G.cl x) = ((G.curve 73).fibre (G.cl x)).ncard := (hV.ncard_fibre _).symm
    rw [e, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet S)
  have h2 : S.card ≤ T.card * 9 := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ g' ∈ T, ((Finset.range 9).image (fun k => (G.gdia 2)^[k] (pre g'))).card
        ≤ ∑ _g' ∈ T, 9 := Finset.sum_le_sum fun g' _ =>
          (Finset.card_image_le).trans (by rw [Finset.card_range])
      _ = T.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : T.card = (Q2.XH 73).deg y := by
    rw [hT, ← Set.ncard_eq_toFinset_card _ hfinY, hYV.ncard_fibre]
  omega

/-- **`lem:CM` step of `lem:Y73`**: `s` fixes no geometric point of `Y` of degree `≤ 2` which is
not a cusp. -/
theorem free_noncusp (hG : X1GeomLink G) (hQ : X1QuotLink Q2) (gH2 : Q2.gH 73 = 2)
    (g : (Q2.XH 73).Pt) (hnc : ¬ (Q2.XH 73).IsCusp ((Q2.XH 73).cl g))
    (hd : (Q2.XH 73).deg ((Q2.XH 73).cl g) ≤ 2) : I.D.sg g ≠ g := by
  intro hfix
  have hp := p73
  have h5 : 5 ≤ 73 := by norm_num
  have hpi := hQ.piH_valid hp h5
  obtain ⟨x, rfl⟩ := I.piHg_surj g
  have h3 : Q2.piHg 73 x = Q2.piHg 73 (G.gdia 3 x) := by rw [← I.s_piH, hfix]
  obtain ⟨k, hk⟩ := (hQ.piH_orbit hp h5 x (G.gdia 3 x)).mp h3
  rw [gH2, hG.gdia_iterate hp h5 (by norm_num) x k] at hk
  have h2 : ∀ j, ¬ 73 ∣ 2 ^ j := fun j h => by
    have := (Nat.Prime.dvd_of_dvd_pow hp h); omega
  -- `⟨2^{8k} · 3⟩` fixes `x`
  have hfx : G.gdia (2 ^ (8 * k) * 3) x = x := by
    rw [hG.gdia_mul hp h5 _ _ x (h2 _) (by norm_num), hk,
      ← hG.gdia_mul hp h5 _ _ x (h2 _) (h2 _), ← pow_add]
    refine hG.gdia_pm1 hp h5 _ x (Or.inl ?_)
    rw [show 8 * k + k = 9 * k by ring, pow_mul, Nat.pow_mod]
    norm_num
  have hnc' : ¬ X.IsCusp (G.cl x) := by
    intro hc
    apply hnc
    have e : (Q2.XH 73).cl (Q2.piHg 73 x) = Q2.piH 73 (G.cl x) := hpi.cl_fg x
    rw [e]
    exact I.piH_cusp _ hc
  have hb : ¬ 73 ∣ 2 ^ (8 * k) * 3 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact h2 _ h
    · omega
  have hcm := hG.cm_bound hp h5 hb (three_not_in_H (8 * k)) hnc' hfx
  have hle := deg_le_nine I hG hQ gH2 x
  omega

end Step3

/-! ## `lem:Y73` -/

/-- **`lem:Y73`** (the Stage 2 field `LemY.Y73`): every non-cuspidal closed point of
`Y = X₁(73)/⟨2⟩` has degree at least `3`.

Proof (the paper's): let `y` be a non-cuspidal closed point of degree `≤ 2`. By `lem:stabgen`
(`stab_noncusp`), `s y = y`; by `lem:CM` (`free_noncusp`), `s` acts freely on the geometric points
of `y`, so these are `g₀` and `s g₀`, which have the same image on `X₀(73)`; that image is a
non-cuspidal rational point of `X₀(73)`, contradicting Mazur. -/
theorem Y73_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (hG : X1GeomLink G)
    (hQ : X1QuotLink Q2) (gH2 : Q2.gH 73 = 2) (I : Y73Inputs Q2) :
    ∀ y : (Q2.XH 73).Cl, ¬ (Q2.XH 73).IsCusp y → 3 ≤ (Q2.XH 73).deg y := by
  intro y hnc
  by_contra hlt
  have hd : (Q2.XH 73).deg y ≤ 2 := by omega
  have hp := p73
  have h5 : 5 ≤ 73 := by norm_num
  have hYV := hQ.XH_valid hp h5
  have hsy := stab_noncusp I y hnc hd
  obtain ⟨g0, hg0⟩ := hYV.nonempty_fibre y
  rw [GCurve.mem_fibre] at hg0
  have hne : I.D.sg g0 ≠ g0 :=
    free_noncusp I hG hQ gH2 g0 (by rw [hg0]; exact hnc) (by rw [hg0]; exact hd)
  -- the geometric points of `y` are `g₀` and `s g₀`
  have hall : ∀ g, (Q2.XH 73).cl g = y → g = g0 ∨ g = I.D.sg g0 := by
    intro g hg
    by_contra h
    push Not at h
    have hsub : ({g0, I.D.sg g0, g} : Set (Q2.XH 73).Pt) ⊆ (Q2.XH 73).fibre y := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [GCurve.mem_fibre]
      rcases hz with rfl | rfl | rfl
      · exact hg0
      · rw [I.s_cl, hg0, hsy]
      · exact hg
    have h3 : ({g0, I.D.sg g0, g} : Set (Q2.XH 73).Pt).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨g0, I.D.sg g0, g, hne.symm, h.1.symm, h.2.symm, rfl⟩
    have := Set.ncard_le_ncard hsub (hYV.finite_fibre y)
    rw [h3, hYV.ncard_fibre] at this
    omega
  -- they have the same image on `X₀(73)`
  have hrho : ∀ g, (Q2.XH 73).cl g = y → (Q2.rhoH 73).fg g = (Q2.rhoH 73).fg g0 := by
    intro g hg
    rcases hall g hg with rfl | rfl
    · rfl
    · obtain ⟨x0, rfl⟩ := I.piHg_surj g0
      rw [I.s_piH, I.rho_pi, I.rho_pi, hQ.pi0_dia hp h5 3 x0 (by norm_num)]
  apply I.mazur73
  have hX0 := hQ.X0_valid hp h5
  have hrv := hQ.rhoH_valid hp h5
  refine ⟨(Q2.rhoH 73).f y, ?_, fun h => hnc (hrv.cusp_of y h)⟩
  rw [← hX0.ncard_fibre, GMap.fibre_image hYV hX0 hrv y]
  have himg : (Q2.rhoH 73).fg '' (Q2.XH 73).fibre y = {(Q2.rhoH 73).fg g0} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, GCurve.mem_fibre]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hrho g hg
    · rintro rfl; exact ⟨g0, hg0, rfl⟩
  rw [himg, Set.ncard_singleton]

end Paper57.Stage3.Lemmas.Y73
