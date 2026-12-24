import Paper57.Stage2.Global.Subcover
import Paper57.Stage2.Sieve.Hecke

/-!
# Paper 57, Stage 2, track A3: the proof of `lem:hecke` on the shared models

Manuscript `Overleaf manuscript` (c179ab2), `sections/05_local.tex`, `\label{lem:hecke}`:

> Let `D` be the trace divisor of a point of order `p` over a number field of degree `d`, let
> `α ∈ ℤ[Δ(p)]` be such that `α J₁(p)(ℚ)` is finite, and let `q ≠ p` be an odd prime. Then the
> divisor `α A_q Z` on `X₁(p)_{𝔽₂}` is principal.
>
> *Proof.* The class `α[D - d c₀]` is torsion, so `A_q α [D - d c₀] = 0` by `lem:torsion` b), and
> hence its reduction `[α A_q (Z + C' - d c₀)]` is `0`. As `α` maps rational cusps to sums of
> rational cusps, and `A_q` kills each rational cusp by `lem:torsion` c), `α A_q (C' - d c₀) = 0`
> as a divisor.

Here `A_q = T_q - 1 - q⟨q⟩` (`sections/02_notation.tex`).

**Conventions** (review 2026-12-23, S1): the diamond operators `X.dia a`, `F.dia a` are the paper's
`(E, P) ↦ (E, aP)`, and `T_q (E, P) = ∑_C (E/C, P mod C)` (the image of `P` under the isogeny
`E → E/C`, not the dual). `A_def`, `Tq_rat` and `torsion_b` are true in this convention; with
`⟨a⟩⁻¹` in place of `⟨a⟩` (the archive's `σ = ⟨r⟩⁻¹` on points) `Tq_rat` fails unless
`q² ≡ ±1 (mod p)`. Evidence that the archive's records use the same operator: the forward
isogeny in `degree21/full67/stage2_chunk.m:59-62` (and the same line in the other sieve
scripts), and the convention logs cited in `review/2026-12-23-stage2-A-adversarial.md`; the
numerical check of `Tq_rat` for 37 pairs `(p, q)` is in `review/stage2-scratch-A3/tq_cusps.log`.

## The models (all shared, apart from `T_q`)

* `X : X1Model` (the interface), `F : F2Model`, `R : RedModel X F`, `H : HeckeF2 F` (track A:
  `H.A q` on divisors of `X₁(p)_{𝔽₂}` and `H.Principal`, `H.alphaDiv`, `R.Zfull`, `R.Dbar_eq`);
* `P : X1Pic X` (track C: `Pic`, `cls`, `divCls`, `J`, `diaP`, `c0`), `RC : RatCusps X`,
  `RP : X1RedPic P R` (track C: `PicF`, `clsF`, `redP`, `divClsF`), as packaged in A2's
  `StabInputs`.
* New abstract data `T : HeckeOps P F` (the analogue for odd `q` of track C's `T2`, `T2P`):
  `T.Tq q x`, the Hecke correspondence `T_q` applied to a closed point `x` of `X₁(p)` over `ℚ` (an
  effective divisor over `ℚ`), `T.TqP p q` (`T_q` on `Pic p`) and `T.TqF q y` (`T_q` applied to a
  closed point `y` of `X₁(p)_{𝔽₂}`).

Defined here: `T.AqP p q = T_q - 1 - q⟨q⟩` on `Pic p`; `clsDivF RP p : F.Div p →+ PicF p` (the
class of a divisor of `X₁(p)_{𝔽₂}`, extending track C's `divClsF`, `clsDivF_divOf`);
`alphaQ P p a α` (the action of `α = ∑ c ⟨a⟩^e` on `Pic p`; `α` a list of pairs `(c, e)`, as in
`HeckeF2.alphaDiv`).

## The facts used (`HeckeNew`, `HeckeShared`), with categories

`HeckeShared` (facts already in the shared models: `X1Link`, `RedLink`, track C's `pdeg_cls`,
`dia_cls` of `X1PicLink`, `redP_cls` of `X1RedPicLink`, `RatCuspLink`), all (M).

`HeckeNew` (new):
* `c0_rat` (M): `c₀` is a rational cusp.
* `Tq_cls` (M): `T_q` on `Pic p` is induced by `T_q` on divisors (as track C's `T2_cls`).
* `A_def` (M, the meaning of track A's `H.A`): `H.A q y = T_q y - y - q⟨q⟩y` for a closed point `y`
  of `X₁(p)_{𝔽₂}`.
* `red_Tq` (M): reduction modulo `2` commutes with `T_q` on divisors (`q` odd, `q ≠ p`: the
  correspondence extends to the smooth model of `X₁(p)` over `ℤ_{(2)}`).
* `A_dia` (M): `A_q` commutes with `⟨a⟩` on divisors of `X₁(p)_{𝔽₂}` (track A's `HeckeEquiv.A_dia`).
* `principal_of_cls` (M, the meaning of `Principal`): a divisor of `X₁(p)_{𝔽₂}` whose class in
  `Pic(X₁(p)_{𝔽₂})` is `0` is principal.
* `torsion_b` (E): `lem:torsion` b) for odd `q`: `A_q` kills `J₁(p)(ℚ)_tors`.
* `Tq_rat` (E): `lem:torsion` c) at the rational cusps: `T_q c = c + q⟨q⟩c` as divisors (as track
  C's `T2_c0` for `q = 2`).

## Result

`hecke_core`: for `p ≥ 5` prime, `p ∤ a`, `q ≠ p` an odd prime: if `α J₁(p)(ℚ)` is finite, then
`H.Principal (H.alphaDiv a α q (R.Zfull w))`. The proof is the paper's.
-/

namespace Paper57.Stage2.Hecke

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model}

/-! ## Hecke operators for odd `q` -/

/-- The Hecke correspondences `T_q` (abstract data, for odd primes `q ≠ p`): on closed points of
`X₁(p)` over `ℚ` (`Tq q x`, the effective divisor `∑_C (E/C, P mod C)` over the `q + 1` subgroups
`C` of order `q`), on `Pic p` (`TqP p q`) and on closed points of `X₁(p)_{𝔽₂}` (`TqF q y`). -/
structure HeckeOps {X : X1Model} (P : X1Pic X) (F : F2Model) : Type where
  /-- `T_q x` for a closed point `x` of `X₁(p)` over `ℚ` -/
  Tq : {p : ℕ} → ℕ → X.Cl p → Multiset (X.Cl p)
  /-- `T_q` on `Pic p` -/
  TqP : (p : ℕ) → ℕ → P.Pic p →+ P.Pic p
  /-- `T_q y` for a closed point `y` of `X₁(p)_{𝔽₂}` -/
  TqF : {p : ℕ} → ℕ → F.Pt p → Multiset (F.Pt p)

/-- `A_q = T_q - 1 - q⟨q⟩` on `Pic p`. -/
def HeckeOps.AqP {P : X1Pic X} (T : HeckeOps P F) (p q : ℕ) : P.Pic p →+ P.Pic p :=
  T.TqP p q - AddMonoidHom.id _ - q • P.diaP p q

theorem HeckeOps.AqP_apply {P : X1Pic X} (T : HeckeOps P F) (p q : ℕ) (c : P.Pic p) :
    T.AqP p q c = T.TqP p q c - c - q • P.diaP p q c := rfl

/-! ## Classes of divisors on `X₁(p)_{𝔽₂}` and the action of `α` on `Pic p` -/

/-- The class in `Pic(X₁(p)_{𝔽₂})` of a divisor of `X₁(p)_{𝔽₂}`: `∑ n_y [y] ↦ ∑ n_y clsF y`. -/
noncomputable def clsDivF {P : X1Pic X} {R : RedModel X F} (RP : X1RedPic P R) (p : ℕ) :
    F.Div p →+ RP.PicF p :=
  Finsupp.liftAddHom fun y => zmultiplesHom (RP.PicF p) (RP.clsF y)

theorem clsDivF_single {P : X1Pic X} {R : RedModel X F} (RP : X1RedPic P R) {p : ℕ} (y : F.Pt p)
    (n : ℤ) : clsDivF RP p (Finsupp.single y n) = n • RP.clsF y := by
  simp [clsDivF]

/-- On effective divisors, `clsDivF` is track C's `divClsF`. -/
theorem clsDivF_divOf {P : X1Pic X} {R : RedModel X F} (RP : X1RedPic P R) {p : ℕ}
    (Z : Multiset (F.Pt p)) : clsDivF RP p (F.divOf Z) = RP.divClsF Z := by
  induction Z using Multiset.induction_on with
  | empty => simp [X1RedPic.divClsF]
  | cons y Z ih =>
    rw [F2Model.divOf_cons, map_add, ih, clsDivF_single, one_smul]
    simp [X1RedPic.divClsF]

theorem divClsF_add {P : X1Pic X} {R : RedModel X F} (RP : X1RedPic P R) {p : ℕ}
    (Z₁ Z₂ : Multiset (F.Pt p)) : RP.divClsF (Z₁ + Z₂) = RP.divClsF Z₁ + RP.divClsF Z₂ := by
  simp [X1RedPic.divClsF, Multiset.map_add, Multiset.sum_add]

theorem divClsF_cons {P : X1Pic X} {R : RedModel X F} (RP : X1RedPic P R) {p : ℕ}
    (y : F.Pt p) (Z : Multiset (F.Pt p)) : RP.divClsF (y ::ₘ Z) = RP.clsF y + RP.divClsF Z := by
  simp [X1RedPic.divClsF]

/-- An iterate of an additive map is additive. -/
theorem iter_add {A : Type*} [AddCommGroup A] (f : A →+ A) (n : ℕ) (x y : A) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

/-- `α = ∑ c ⟨a⟩^e` acting on `Pic p` (with `⟨a⟩^e` the `e`-th iterate of `diaP p a`). -/
noncomputable def alphaQ (P : X1Pic X) (p a : ℕ) (α : List (ℤ × ℕ)) : P.Pic p →+ P.Pic p :=
  AddMonoidHom.mk' (fun c => (α.map fun ce => ce.1 • (P.diaP p a)^[ce.2] c).sum) (by
    intro x y
    induction α with
    | nil => simp
    | cons ce α ih =>
      simp only [List.map_cons, List.sum_cons, iter_add, smul_add] at ih ⊢
      rw [ih]; abel)

theorem alphaQ_apply (P : X1Pic X) (p a : ℕ) (α : List (ℤ × ℕ)) (c : P.Pic p) :
    alphaQ P p a α c = (α.map fun ce => ce.1 • (P.diaP p a)^[ce.2] c).sum := rfl

/-- `α A_q` is additive in the multiset. -/
theorem alphaDiv_add (H : HeckeF2 F) {p : ℕ} (a : ℕ) (α : List (ℤ × ℕ)) (q : ℕ)
    (Z₁ Z₂ : Multiset (F.Pt p)) :
    H.alphaDiv a α q (Z₁ + Z₂) = H.alphaDiv a α q Z₁ + H.alphaDiv a α q Z₂ := by
  unfold HeckeF2.alphaDiv
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro ce _
  rw [F2Model.divOf_add, map_add, map_add, smul_add]

/-! ## The facts used -/

/-- The facts of the shared models used in the proof of `lem:hecke` (all (M); each is a field, or
a consequence, of `X1Link`, track A's `RedLink`, and track C's `X1PicLink`, `X1RedPicLink`,
`RatCuspLink`: see `HeckeShared.ofStab` in `Local4.lean`). -/
structure HeckeShared {X : X1Model} {F : F2Model} (R : RedModel X F) (P : X1Pic X)
    (RC : RatCusps X) (RP : X1RedPic P R) : Prop where
  /-- (M) the shared interface -/
  hX : X1Link X
  /-- (M) track A's `RedLink` -/
  hR : RedLink R
  /-- (M) track C's `X1PicLink.pdeg_cls`: the class of a closed point has its degree -/
  pdeg_cls : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : X.Cl p, P.pdeg p (P.cls x) = X.deg x
  /-- (M) track C's `X1PicLink.dia_cls`: `⟨a⟩` on `Pic p` is induced by `⟨a⟩` on closed points -/
  dia_cls : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (x : X.Cl p), ¬ p ∣ a →
    P.diaP p a (P.cls x) = P.cls (X.dia a x)
  /-- (M) track C's `X1RedPicLink.redP_cls`: the reduction of the class of `x` is the class of the
  reduction `x̄` -/
  redP_cls : ∀ p, p.Prime → 5 ≤ p → ∀ x : X.Cl p, RP.redP p (P.cls x) = RP.divClsF (R.red x)
  /-- (M) track C's `RatCuspLink` at every prime `p ≥ 5` (used: `rat_deg`, `rat_dia`, `lift`) -/
  ratCusp : ∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p

/-- The new facts used in the proof of `lem:hecke`, with categories: (E) external theorem, (M)
model comparison. -/
structure HeckeNew {X : X1Model} {F : F2Model} (R : RedModel X F) (H : HeckeF2 F) (P : X1Pic X)
    (RC : RatCusps X) (RP : X1RedPic P R) (T : HeckeOps P F) : Prop where
  /-- (M) the rational point `c₀` of track C's `X1Pic` is a rational cusp -/
  c0_rat : ∀ p, p.Prime → 5 ≤ p → RC.IsRat (P.c0 p)
  /-- (M) `T_q` on `Pic p` is induced by `T_q` on divisors (as track C's `T2_cls`) -/
  Tq_cls : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ x : X.Cl p,
    P.divCls (T.Tq q x) = T.TqP p q (P.cls x)
  /-- (M, the meaning of track A's `H.A`) `H.A q` is `A_q = T_q - 1 - q⟨q⟩` on divisors of
  `X₁(p)_{𝔽₂}`: `H.A q y = T_q y - y - q⟨q⟩y` for a closed point `y` -/
  A_def : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ y : F.Pt p,
    H.A q (Finsupp.single y 1) =
      F.divOf (T.TqF q y) - Finsupp.single y 1 - (q : ℤ) • Finsupp.single (F.dia q y) 1
  /-- (M) reduction modulo `2` commutes with `T_q` (`q` odd, `q ≠ p`: the correspondence `T_q`
  extends to the smooth model of `X₁(p)` over `ℤ_{(2)}`, compatibly with specialisation) -/
  red_Tq : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ x : X.Cl p,
    (T.Tq q x).bind R.red = (R.red x).bind (T.TqF q)
  /-- (M) `A_q` commutes with the diamond operators on divisors of `X₁(p)_{𝔽₂}` (the Hecke
  correspondences commute with the automorphisms `⟨a⟩`; track A's `HeckeEquiv.A_dia`) -/
  A_dia : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ a, ¬ p ∣ a → ∀ B : F.Div p,
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M, the meaning of `Principal`) a divisor of `X₁(p)_{𝔽₂}` whose class in
  `Pic(X₁(p)_{𝔽₂})` is `0` is principal -/
  principal_of_cls : ∀ p, p.Prime → 5 ≤ p → ∀ B : F.Div p, clsDivF RP p B = 0 → H.Principal B
  /-- (E) `lem:torsion` b) for odd `q` (`H` trivial): for an odd prime `q ≠ p`,
  `A_q = T_q - 1 - q⟨q⟩` kills `J₁(p)(ℚ)_tors` (the Eichler–Shimura relation
  `T_q = Frob_q + q⟨q⟩Frob_q^{-1}` modulo `q`, so `A_q` kills `J₁(p)(𝔽_q)`, and `[katz, Appendix]`:
  reduction modulo the odd prime `q` is injective on `J₁(p)(ℚ)_tors`) -/
  torsion_b : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p →
    ∀ c ∈ P.J p, IsOfFinAddOrder c → T.AqP p q c = 0
  /-- (E) `lem:torsion` c) at the rational cusps, odd `q ≠ p`: `T_q c = c + q⟨q⟩c` as divisors
  (`[DKSS]`, remark after Proposition 2.4, `[parent]`, Sections 1.5 and 2.4, transported by the
  Atkin–Lehner involution, as in the proof of `lem:torsion`; as track C's `T2_c0` for `q = 2`) -/
  Tq_rat : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ c : X.Cl p, RC.IsRat c →
    T.Tq q c = c ::ₘ Multiset.replicate q (X.dia q c)

/-! ## Consequences of the shared facts -/

section Shared

variable {R : RedModel X F} {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R}
  (S : HeckeShared R P RC RP)
include S

theorem HeckeShared.pdeg_divCls {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (D : Multiset (X.Cl p)) :
    P.pdeg p (P.divCls D) = (X.divDeg D : ℤ) := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Pic.divCls, X1Model.divDeg]
  | cons x D ih =>
    rw [P.divCls_cons, map_add, ih, S.pdeg_cls hp h5 x, divDeg_cons, Nat.cast_add]

theorem HeckeShared.divCls_map_dia {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (D : Multiset (X.Cl p)) : P.divCls (D.map (X.dia a)) = P.diaP p a (P.divCls D) := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Pic.divCls]
  | cons x D ih =>
    rw [Multiset.map_cons, P.divCls_cons, ih, P.divCls_cons, map_add, S.dia_cls hp h5 a x ha]

theorem HeckeShared.divCls_map_iter {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (e : ℕ) (M : Multiset (X.Cl p)) :
    P.divCls (M.map (X.dia a)^[e]) = (P.diaP p a)^[e] (P.divCls M) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ', ← Multiset.map_map, S.divCls_map_dia hp h5 ha, ih,
      Function.iterate_succ_apply']

theorem HeckeShared.redP_divCls {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (M : Multiset (X.Cl p)) :
    RP.redP p (P.divCls M) = RP.divClsF (M.bind R.red) := by
  induction M using Multiset.induction_on with
  | empty => simp [X1Pic.divCls, X1RedPic.divClsF]
  | cons x M ih =>
    rw [P.divCls_cons, map_add, ih, S.redP_cls p hp h5, Multiset.cons_bind, divClsF_add]

end Shared

theorem bind_map_iter {R : RedModel X F} {p : ℕ} (hR : RedLinkAt R p) {a : ℕ} (ha : ¬ p ∣ a)
    (e : ℕ) (M : Multiset (X.Cl p)) :
    (M.map (X.dia a)^[e]).bind R.red = (M.bind R.red).map (F.dia a)^[e] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ', ← Multiset.map_map, bind_map_dia hR ha, ih, Multiset.map_map,
      Function.iterate_succ']

theorem rat_iter {RC : RatCusps X} {F : F2Model} {R : RedModel X F} {p : ℕ}
    (hRC : RatCuspLink RC R p) {a : ℕ} (ha : ¬ p ∣ a) (e : ℕ) {c : X.Cl p} (hc : RC.IsRat c) :
    RC.IsRat ((X.dia a)^[e] c) := by
  induction e with
  | zero => exact hc
  | succ e ih => rw [Function.iterate_succ_apply']; exact hRC.rat_dia a _ ha ih

/-- `A_q` commutes with the iterates of `⟨a⟩` on divisors of `X₁(p)_{𝔽₂}`. -/
theorem A_tr_iter {H : HeckeF2 F} {p q a : ℕ}
    (hA : ∀ B : F.Div p, H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)) (e : ℕ)
    (B : F.Div p) : H.A q (F.tr (F.dia a)^[e] B) = F.tr (F.dia a)^[e] (H.A q B) := by
  induction e with
  | zero => simp [F2Model.tr_id]
  | succ e ih =>
    rw [Function.iterate_succ', F2Model.tr_comp, hA, ih, F2Model.tr_comp]

/-! ## The proof -/

section Proof

variable {R : RedModel X F} {H : HeckeF2 F} {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R}
  {T : HeckeOps P F}

theorem not_dvd_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) : ¬ p ∣ q :=
  fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm

/-- The class of `A_q Z` on `X₁(p)_{𝔽₂}`, from `A_def`. -/
theorem clsDivF_A_divOf (I : HeckeNew R H P RC RP T) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (Z : Multiset (F.Pt p)) :
    clsDivF RP p (H.A q (F.divOf Z)) =
      RP.divClsF (Z.bind (T.TqF q)) - RP.divClsF Z - q • RP.divClsF (Z.map (F.dia q)) := by
  induction Z using Multiset.induction_on with
  | empty => simp [X1RedPic.divClsF]
  | cons y Z ih =>
    rw [F2Model.divOf_cons, map_add, map_add, ih, I.A_def p hp h5 q hq hq2 hqp y, map_sub,
      map_sub, map_zsmul, clsDivF_divOf, clsDivF_single, clsDivF_single, Multiset.cons_bind,
      Multiset.map_cons, divClsF_add, divClsF_cons, divClsF_cons, one_smul, one_smul,
      natCast_zsmul]
    rw [smul_add]
    abel

/-- (derived) reduction of classes commutes with `A_q`: `red [A_q x] = [A_q x̄]`. -/
theorem redP_Aq (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (x : X.Cl p) :
    RP.redP p (T.AqP p q (P.cls x)) = clsDivF RP p (H.A q (F.divOf (R.red x))) := by
  have hpq := not_dvd_of_prime_ne hp hq hqp
  rw [clsDivF_A_divOf I hp h5 hq hq2 hqp, T.AqP_apply, map_sub, map_sub, map_nsmul,
    ← I.Tq_cls p hp h5 q hq hq2 hqp, S.redP_divCls hp h5, I.red_Tq p hp h5 q hq hq2 hqp,
    S.dia_cls hp h5 q x hpq, S.redP_cls p hp h5, S.redP_cls p hp h5, S.hR.red_dia]

/-- `red [A_q M] = [A_q M̄]` for an effective divisor `M` over `ℚ`. -/
theorem redP_Aq_divCls (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (M : Multiset (X.Cl p)) :
    RP.redP p (T.AqP p q (P.divCls M)) = clsDivF RP p (H.A q (F.divOf (M.bind R.red))) := by
  induction M using Multiset.induction_on with
  | empty => simp [X1Pic.divCls]
  | cons x M ih =>
    rw [P.divCls_cons, map_add, map_add, ih, redP_Aq S I hp h5 hq hq2 hqp, Multiset.cons_bind,
      F2Model.divOf_add, map_add, map_add]

/-- (derived) `lem:torsion` c) on classes: `A_q [c] = 0` for a rational cusp `c`. -/
theorem Aq_ratCusp (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) {c : X.Cl p}
    (hc : RC.IsRat c) : T.AqP p q (P.cls c) = 0 := by
  rw [T.AqP_apply, ← I.Tq_cls p hp h5 q hq hq2 hqp, I.Tq_rat p hp h5 q hq hq2 hqp c hc,
    P.divCls_cons, P.divCls_replicate, S.dia_cls hp h5 q c (not_dvd_of_prime_ne hp hq hqp)]
  abel

/-- `α [M] = ∑ c [⟨a⟩^e M]` for an effective divisor `M` over `ℚ`. -/
theorem alphaQ_divCls (S : HeckeShared R P RC RP) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ}
    (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) (M : Multiset (X.Cl p)) :
    alphaQ P p a α (P.divCls M) =
      (α.map fun ce => ce.1 • P.divCls (M.map (X.dia a)^[ce.2])).sum := by
  rw [alphaQ_apply]
  congr 1
  apply List.map_congr_left
  intro ce _
  rw [S.divCls_map_iter hp h5 ha]

/-- The key identity: the class of `α A_q M̄` is the reduction of `A_q α [M]`. -/
theorem clsDivF_alphaDiv (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (M : Multiset (X.Cl p)) :
    clsDivF RP p (H.alphaDiv a α q (M.bind R.red)) =
      RP.redP p (T.AqP p q (alphaQ P p a α (P.divCls M))) := by
  rw [alphaQ_divCls S hp h5 ha, map_list_sum, map_list_sum, HeckeF2.alphaDiv, map_list_sum,
    List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ce _
  simp only [Function.comp_apply, map_zsmul]
  rw [redP_Aq_divCls S I hp h5 hq hq2 hqp, bind_map_iter (Global.RedLink.toAt S.hR p) ha,
    F2Model.divOf_map, A_tr_iter (I.A_dia p hp h5 q hq hq2 hqp a ha)]

/-- `A_q α [C] = 0` for a divisor `C` of rational cusps. -/
theorem Aq_alphaQ_ratCusps (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (C : Multiset (X.Cl p))
    (hC : ∀ c ∈ C, RC.IsRat c) : T.AqP p q (alphaQ P p a α (P.divCls C)) = 0 := by
  have hRC := S.ratCusp p hp h5
  have hN : ∀ N : Multiset (X.Cl p), (∀ c ∈ N, RC.IsRat c) → T.AqP p q (P.divCls N) = 0 := by
    intro N hN
    induction N using Multiset.induction_on with
    | empty => simp [X1Pic.divCls]
    | cons x N ih =>
      rw [P.divCls_cons, map_add, Aq_ratCusp S I hp h5 hq hq2 hqp
        (hN x (Multiset.mem_cons_self x N)),
        ih (fun c hc => hN c (Multiset.mem_cons_of_mem hc)), add_zero]
  rw [alphaQ_divCls S hp h5 ha, map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨ce, -, rfl⟩ := List.mem_map.1 hz
  simp only [Function.comp_apply, map_zsmul]
  rw [hN _ (fun c hc => by
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
    exact rat_iter hRC ha ce.2 (hC c' hc')), smul_zero]

/-- A torsion class has degree `0`. -/
theorem mem_J_of_torsion (P : X1Pic X) {p : ℕ} {c : P.Pic p} (h : IsOfFinAddOrder c) :
    c ∈ P.J p := by
  obtain ⟨n, hn, hnc⟩ := h.exists_nsmul_eq_zero
  change P.pdeg p c = 0
  have h1 : P.pdeg p (n • c) = 0 := by rw [hnc, map_zero]
  rw [map_nsmul, nsmul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (by exact_mod_cast h2) hn.ne'
  · exact h2

/-- **`lem:hecke` on the shared models** (the paper's proof). For a prime `p ≥ 5`, `σ = ⟨a⟩` with
`p ∤ a`, `α = ∑ c σ^e`, and an odd prime `q ≠ p`: if `α J₁(p)(ℚ)` is finite, then `α A_q Z` is
principal on `X₁(p)_{𝔽₂}`, where `Z = R.Zfull w` is the part off the `𝔽₂`-rational cusps of the
reduction of the trace divisor. -/
theorem hecke_core (S : HeckeShared R P RC RP) (I : HeckeNew R H P RC RP T) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {d : ℕ} (w : PointOfOrder d p) {a : ℕ} (ha : ¬ p ∣ a)
    (α : List (ℤ × ℕ)) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hfin : (alphaQ P p a α '' P.J p).Finite) :
    H.Principal (H.alphaDiv a α q (R.Zfull w)) := by
  have hRC := S.ratCusp p hp h5
  set D := X.trace w with hD
  set c0 := P.c0 p
  have hc0 : RC.IsRat c0 := I.c0_rat p hp h5
  -- `T = [D] - d c₀ ∈ J₁(p)(ℚ)`
  set T₀ : P.Pic p := P.divCls D - (d : ℤ) • P.cls c0 with hT₀
  have hTJ : T₀ ∈ P.J p := by
    change P.pdeg p T₀ = 0
    rw [hT₀, map_sub, map_zsmul, S.pdeg_divCls hp h5, S.pdeg_cls hp h5,
      hRC.rat_deg c0 hc0, S.hX.trace_deg w]
    simp
  -- `α T` is torsion, so `A_q α T = 0` (`lem:torsion` b))
  have htor : IsOfFinAddOrder (alphaQ P p a α T₀) :=
    isOfFinAddOrder_of_finite_multiples hfin (fun n => ⟨n • T₀, by
      change P.pdeg p (n • T₀) = 0
      rw [map_nsmul, show P.pdeg p T₀ = 0 from hTJ, smul_zero], map_nsmul _ n T₀⟩)
  have hAT : T.AqP p q (alphaQ P p a α T₀) = 0 :=
    I.torsion_b p hp h5 q hq hq2 hqp _ (mem_J_of_torsion P htor) htor
  -- `A_q α c₀ = 0` (`lem:torsion` c)), so `A_q α [D] = 0`
  have hAc0 : T.AqP p q (alphaQ P p a α (P.cls c0)) = 0 := by
    have := Aq_alphaQ_ratCusps S I hp h5 ha α hq hq2 hqp {c0}
      (fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact hc0)
    simpa [X1Pic.divCls] using this
  have hAD : T.AqP p q (alphaQ P p a α (P.divCls D)) = 0 := by
    have hsplit : P.divCls D = T₀ + (d : ℤ) • P.cls c0 := by rw [hT₀]; abel
    rw [hsplit, map_add, map_add, map_zsmul, map_zsmul, hAT, hAc0, smul_zero, add_zero]
  -- the class of `α A_q D̄` is `0`
  have hDbar : clsDivF RP p (H.alphaDiv a α q (R.Dbar w)) = 0 := by
    rw [RedModel.Dbar, ← hD, clsDivF_alphaDiv S I hp h5 ha α hq hq2 hqp, hAD, map_zero]
  -- `C' = C̄` for a divisor `C` of rational cusps, and the class of `α A_q C'` is `0`
  obtain ⟨C, hC, hCC⟩ := exists_lift hRC (R.Cprime w)
    (fun y hy => (Multiset.mem_filter.1 hy).2)
  have hCbar : clsDivF RP p (H.alphaDiv a α q (R.Cprime w)) = 0 := by
    rw [← hCC, clsDivF_alphaDiv S I hp h5 ha α hq hq2 hqp,
      Aq_alphaQ_ratCusps S I hp h5 ha α hq hq2 hqp C hC, map_zero]
  -- hence the class of `α A_q Z` is `0`
  apply I.principal_of_cls p hp h5
  rw [R.Dbar_eq, alphaDiv_add, map_add, hCbar, add_zero] at hDbar
  exact hDbar

end Proof


/-!
## `lem:finite` for the `α` of Table `alpha`

Manuscript `Overleaf manuscript` (c179ab2): `lem:finite` (`sections/02_notation.tex`) and Table `alpha`
(`sections/05_local.tex`, `\label{table:alpha}`): the `α` "kill the trivial character and the
strange characters of orders `6`, `12` and `10` modulo `61`, `97` and `101`".

* `alphaFin a α ∈ ℤ[ℕ]` is `α = ∑ c σ^e` with `σ = ⟨a⟩`, as track C's finitely supported functions;
  `act_alphaFin`: it acts on `Pic p` as `alphaQ P p a α` (with track C's (M) `X1PicDia`);
  `charEval_alphaFin`: `χ(α) = ∑ c χ(a)^e`.
* `alphaQ_finite`: track C's `LemFiniteGen` (E) gives `α J₁(p)(ℚ)` finite when `∑ c = 0` and
  `∑ c χ(a)^e = 0` for every strange `χ`.
* The character computations: `χ(a)` is a primitive `ord(χ)`-th root of unity for a generator
  `⟨a⟩` of `Δ(p)` and an even `χ` (`isPrimitiveRoot_chi`; from a fixed generator `g` (`5` at `97`,
  `2` at `101`, track C's `gen_surj_check`) and the finite checks `rel97`, `rel101`: every generator
  is `±g^m` with `m` prime to `#Δ(p)`); then `χ(σ)^6 = 1` at `61` (order `6`), `χ(σ)^{12} = 1`,
  `χ(σ)^6 = -1`, `Φ₁₂(χ(σ)) = 0` at `97` (order `12`), `χ(σ)^5 = -1` at `101` (order `10`).
-/



/-! ## `α` as an element of `ℤ[ℕ]` -/

/-- `α = ∑ c [a^e] ∈ ℤ[ℕ]`. -/
noncomputable def alphaFin (a : ℕ) (α : List (ℤ × ℕ)) : ℕ →₀ ℤ :=
  (α.map fun ce => Finsupp.single (a ^ ce.2) ce.1).sum

theorem diaP_pow {P : X1Pic X} (hD : X1PicDia P) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ}
    (ha : ¬ p ∣ a) (e : ℕ) (c : P.Pic p) : P.diaP p (a ^ e) c = (P.diaP p a)^[e] c := by
  induction e generalizing c with
  | zero => rw [pow_zero, hD.diaP_one hp h5]; rfl
  | succ e ih =>
    rw [pow_succ, hD.diaP_mul hp h5 _ _ c (fun h => ha (hp.dvd_of_dvd_pow h)) ha, ih,
      Function.iterate_succ_apply]

theorem act_alphaFin {P : X1Pic X} (hD : X1PicDia P) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ}
    (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) (c : P.Pic p) :
    P.act p (alphaFin a α) c = alphaQ P p a α c := by
  induction α with
  | nil => simp [alphaFin, X1Pic.act, alphaQ_apply]
  | cons ce α ih =>
    rw [alphaQ_apply] at ih ⊢
    simp only [alphaFin, List.map_cons, List.sum_cons] at ih ⊢
    rw [act_add, act_single, ih, diaP_pow hD hp h5 ha]

theorem charEval_alphaFin {p : ℕ} (χ : DirichletCharacter ℂ p) (a : ℕ) (α : List (ℤ × ℕ)) :
    charEval χ (alphaFin a α) = (α.map fun ce => (ce.1 : ℂ) * χ (a : ZMod p) ^ ce.2).sum := by
  induction α with
  | nil => simp [alphaFin, charEval]
  | cons ce α ih =>
    simp only [alphaFin, List.map_cons, List.sum_cons] at ih ⊢
    rw [charEval_add, charEval_single, ih, Nat.cast_pow, map_pow]

theorem coeffSum_alphaFin (a : ℕ) (α : List (ℤ × ℕ)) :
    ((alphaFin a α).sum fun _ n => n) = (α.map (·.1)).sum := by
  induction α with
  | nil => simp [alphaFin]
  | cons ce α ih =>
    simp only [alphaFin, List.map_cons, List.sum_cons] at ih ⊢
    rw [coeffSum_add, coeffSum_single, ih]

theorem mem_support_alphaFin {a b : ℕ} {α : List (ℤ × ℕ)} (h : b ∈ (alphaFin a α).support) :
    ∃ e, b = a ^ e := by
  induction α with
  | nil => simp [alphaFin] at h
  | cons ce α ih =>
    simp only [alphaFin, List.map_cons, List.sum_cons] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h1
    · exact ⟨ce.2, Finset.mem_singleton.mp (Finsupp.support_single_subset h1)⟩
    · exact ih h1

/-- `lem:finite` (track C's `LemFiniteGen`, (E)) for `α = ∑ c σ^e`, `σ = ⟨a⟩`: if `∑ c = 0` and
`∑ c χ(a)^e = 0` for every strange character `χ`, then `α J₁(p)(ℚ)` is finite. -/
theorem alphaQ_finite {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (hL : LemFiniteGen P IsStrange) (hD : X1PicDia P) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {a : ℕ} (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) (hsum : (α.map (·.1)).sum = 0)
    (hχ : ∀ χ, IsStrange p χ → (α.map fun ce => (ce.1 : ℂ) * χ (a : ZMod p) ^ ce.2).sum = 0) :
    (alphaQ P p a α '' P.J p).Finite := by
  have h := hL p hp h5 (alphaFin a α)
    (fun b hb => by
      obtain ⟨e, rfl⟩ := mem_support_alphaFin hb
      exact fun h => ha (hp.dvd_of_dvd_pow h))
    (by rw [coeffSum_alphaFin, hsum])
    (fun χ hs => by rw [charEval_alphaFin, hχ χ hs])
  have heq : P.act p (alphaFin a α) = ⇑(alphaQ P p a α) := by
    funext c; exact act_alphaFin hD hp h5 ha α c
  rwa [heq] at h

/-! ## Characters and generators of `Δ(p)` -/

section Chars

variable {p : ℕ} [hp : Fact p.Prime]

/-- `χ(a)^{ord χ} = 1` for `p ∤ a`. -/
theorem chi_pow_orderOf (χ : DirichletCharacter ℂ p) {a : ℕ} (ha : ¬ p ∣ a) :
    χ (a : ZMod p) ^ orderOf χ = 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hu : IsUnit (a : ZMod p) := isUnit_iff_ne_zero.mpr ha0
  rw [← hu.unit_spec, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

/-- The class of `a` modulo `p` is `±g^m`, so `χ(a) = χ(g)^m` for an even character. -/
theorem chi_eq_pow_of_rel {χ : DirichletCharacter ℂ p} (hχ : χ.Even) {g a m : ℕ}
    (h : g ^ m % p = a % p ∨ (g ^ m + a % p) % p = 0) :
    χ (a : ZMod p) = χ (g : ZMod p) ^ m := by
  have hamod : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := ZMod.natCast_mod a p
  rcases h with h | h
  · have : (a : ZMod p) = (g : ZMod p) ^ m := by
      rw [← hamod, ← h, ZMod.natCast_mod, Nat.cast_pow]
    rw [this, map_pow]
  · have h0 : ((g ^ m + a % p : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
    push_cast at h0
    rw [ZMod.natCast_mod] at h0
    have : (a : ZMod p) = -((g : ZMod p) ^ m) := eq_neg_of_add_eq_zero_right h0
    rw [this, hχ.eval_neg, map_pow]

/-- If `g` generates `Δ(p)` (every class is `±g^k`) and `χ` is even, then `χ(g)^j = 1` implies
`χ^j = 1`. -/
theorem pow_eq_one_of_gen {g : ℕ}
    (hgen : ∀ a < p, 0 < a → ∃ k < p, g ^ k % p = a ∨ (g ^ k + a) % p = 0)
    {χ : DirichletCharacter ℂ p} (hχ : χ.Even) {j : ℕ} (h : χ (g : ZMod p) ^ j = 1) :
    χ ^ j = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  set n := (u : ZMod p).val with hn
  have hnpos : 0 < n := by
    rw [hn, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact u.ne_zero
  have hnlt : n < p := ZMod.val_lt _
  have hnu : ((n : ℕ) : ZMod p) = u := ZMod.natCast_zmod_val _
  obtain ⟨k, -, hk⟩ := hgen n hnlt hnpos
  have hrel : g ^ k % p = n % p ∨ (g ^ k + n % p) % p = 0 := by
    rw [Nat.mod_eq_of_lt hnlt]; exact hk
  rw [← hnu, chi_eq_pow_of_rel hχ hrel, ← pow_mul, mul_comm, pow_mul, h, one_pow]

/-- For a generator `g` of `Δ(p)` and an even `χ`, `χ(g)` is a primitive `ord(χ)`-th root of
unity. -/
theorem isPrimitiveRoot_chi_gen {g : ℕ} (hg : ¬ p ∣ g)
    (hgen : ∀ a < p, 0 < a → ∃ k < p, g ^ k % p = a ∨ (g ^ k + a) % p = 0)
    {χ : DirichletCharacter ℂ p} (hχ : χ.Even) :
    IsPrimitiveRoot (χ (g : ZMod p)) (orderOf χ) where
  pow_eq_one := chi_pow_orderOf χ hg
  dvd_of_pow_eq_one _ hl := orderOf_dvd_of_pow_eq_one (pow_eq_one_of_gen hgen hχ hl)

/-- If `a ≡ ±g^m` with `m` prime to `ord(χ)`, then `χ(a)` is a primitive `ord(χ)`-th root of
unity. -/
theorem isPrimitiveRoot_chi {g : ℕ} (hg : ¬ p ∣ g)
    (hgen : ∀ a < p, 0 < a → ∃ k < p, g ^ k % p = a ∨ (g ^ k + a) % p = 0)
    {χ : DirichletCharacter ℂ p} (hχ : χ.Even) {a m : ℕ}
    (hrel : g ^ m % p = a % p ∨ (g ^ m + a % p) % p = 0) (hm : m.Coprime (orderOf χ)) :
    IsPrimitiveRoot (χ (a : ZMod p)) (orderOf χ) := by
  rw [chi_eq_pow_of_rel hχ hrel]
  exact (isPrimitiveRoot_chi_gen hg hgen hχ).pow_of_coprime m hm

end Chars

/-- `IsDiamondOrder` depends only on the residue. -/
theorem isDiamondOrder_mod {p a k : ℕ} (h : IsDiamondOrder p a k) : IsDiamondOrder p (a % p) k := by
  have e : ∀ j, (a % p) ^ j % p = a ^ j % p := fun j => (Nat.pow_mod a j p).symm
  unfold IsDiamondOrder at h ⊢
  simp only [e]
  exact h

set_option maxRecDepth 100000 in
/-- (F) Every generator of `Δ(97)` is `±5^m` with `m` prime to `48`. -/
theorem rel97 : ∀ a < 97, IsDiamondOrder 97 a 48 →
    ∃ m < 48, Nat.Coprime m 48 ∧ (5 ^ m % 97 = a ∨ (5 ^ m + a) % 97 = 0) := by
  decide

set_option maxRecDepth 100000 in
/-- (F) Every generator of `Δ(101)` is `±2^m` with `m` prime to `50`. -/
theorem rel101 : ∀ a < 101, IsDiamondOrder 101 a 50 →
    ∃ m < 50, Nat.Coprime m 50 ∧ (2 ^ m % 101 = a ∨ (2 ^ m + a) % 101 = 0) := by
  decide

set_option maxRecDepth 100000 in
/-- (F) `5` generates `Δ(97)` (every nonzero class is `±5^k`). -/
theorem gen97 : ∀ a < 97, 0 < a → ∃ k < 97, 5 ^ k % 97 = a ∨ (5 ^ k + a) % 97 = 0 := by
  decide

set_option maxRecDepth 100000 in
/-- (F) `2` generates `Δ(101)`. -/
theorem gen101 : ∀ a < 101, 0 < a → ∃ k < 101, 2 ^ k % 101 = a ∨ (2 ^ k + a) % 101 = 0 := by
  decide

/-- For a generator `⟨a⟩` of `Δ(97)` and an even character `χ` of order `12`, `χ(a)` is a primitive
`12`-th root of unity. -/
theorem prim97 {a : ℕ} (ha : IsDiamondOrder 97 a 48) {χ : DirichletCharacter ℂ 97}
    (hχ : χ.Even) (hord : orderOf χ = 12) : IsPrimitiveRoot (χ (a : ZMod 97)) 12 := by
  have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  obtain ⟨m, -, hm, hrel⟩ := rel97 (a % 97) (Nat.mod_lt _ (by norm_num)) (isDiamondOrder_mod ha)
  rw [← hord]
  refine isPrimitiveRoot_chi (g := 5) (by norm_num) gen97 hχ (m := m) ?_ ?_
  · exact hrel
  · rw [hord]
    exact Nat.Coprime.coprime_dvd_right (by norm_num) hm

/-- For a generator `⟨a⟩` of `Δ(101)` and an even character `χ` of order `10`, `χ(a)` is a
primitive `10`-th root of unity. -/
theorem prim101 {a : ℕ} (ha : IsDiamondOrder 101 a 50) {χ : DirichletCharacter ℂ 101}
    (hχ : χ.Even) (hord : orderOf χ = 10) : IsPrimitiveRoot (χ (a : ZMod 101)) 10 := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  obtain ⟨m, -, hm, hrel⟩ := rel101 (a % 101) (Nat.mod_lt _ (by norm_num)) (isDiamondOrder_mod ha)
  rw [← hord]
  refine isPrimitiveRoot_chi (g := 2) (by norm_num) gen101 hχ (m := m) ?_ ?_
  · exact hrel
  · rw [hord]
    exact Nat.Coprime.coprime_dvd_right (by norm_num) hm

/-- `ζ^{n/2} = -1` for a primitive `n`-th root of unity, `n = 2e`. -/
theorem pow_half_eq_neg_one {ζ : ℂ} {e : ℕ} (he : 0 < e) (h : IsPrimitiveRoot ζ (2 * e)) :
    ζ ^ e = -1 := by
  have h1 : ζ ^ e * ζ ^ e = 1 := by rw [← pow_add, ← two_mul]; exact h.pow_eq_one
  rcases mul_self_eq_one_iff.mp h1 with h2 | h2
  · have := h.dvd_of_pow_eq_one e h2
    have := Nat.le_of_dvd he this
    omega
  · exact h2

/-! ## The character sums of Table `alpha` -/

/-- The `α` at `101`, `(σ - 1)(σ⁵ + 1)`, kills a character with `χ(σ)` a primitive `10`-th root. -/
theorem charSum_101 {ζ : ℂ} (h : IsPrimitiveRoot ζ 10) :
    (([(1, 6), (-1, 5), (1, 1), (-1, 0)] : List (ℤ × ℕ)).map
      fun ce => (ce.1 : ℂ) * ζ ^ ce.2).sum = 0 := by
  have h5 : ζ ^ 5 = -1 := pow_half_eq_neg_one (e := 5) (by norm_num) h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  linear_combination (ζ - 1) * h5

/-- `σ⁶ - 1` kills a character with `χ(σ)^6 = 1`. -/
theorem charSum_61 {ζ : ℂ} (h : ζ ^ 6 = 1) :
    (([(1, 6), (-1, 0)] : List (ℤ × ℕ)).map fun ce => (ce.1 : ℂ) * ζ ^ ce.2).sum = 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  linear_combination h

/-- The three `α` at `97` kill a character with `χ(σ)` a primitive `12`-th root. -/
theorem charSum_97 {ζ : ℂ} (h : IsPrimitiveRoot ζ 12) {α : List (ℤ × ℕ)} (hα : α ∈ alphas97) :
    (α.map fun ce => (ce.1 : ℂ) * ζ ^ ce.2).sum = 0 := by
  have h12 : ζ ^ 12 = 1 := h.pow_eq_one
  have h6 : ζ ^ 6 = -1 := pow_half_eq_neg_one (e := 6) (by norm_num) h
  have h4 : ζ ^ 4 ≠ 1 := fun h4 => by
    have := h.dvd_of_pow_eq_one 4 h4
    norm_num at this
  -- `Φ₁₂(ζ) = ζ⁴ - ζ² + 1 = 0`: `(ζ² + 1) Φ₁₂(ζ) = ζ⁶ + 1 = 0` and `ζ² ≠ -1`
  have hphi : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
    have hprod : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp hprod with h2 | h2
    · exfalso
      apply h4
      have : ζ ^ 2 = -1 := by linear_combination h2
      calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this]; norm_num
    · exact h2
  simp only [alphas97, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> push_cast
  · linear_combination h12
  · linear_combination (ζ - 1) * hphi
  · linear_combination (ζ - 1) * h6

/-!
## `HeckeInputs` and `heckeLemma_of`

`HeckeInputs R H` collects, over track A's `X`, `F`, `R`, `H`, the models and facts used in the
proof of `lem:hecke` (`sections/05_local.tex`) for the `α` of Table `alpha`:

* shared models (track C, packaged as in A2's `StabInputs`): `P : X1Pic X`, `RC : RatCusps X`,
  `RP : X1RedPic P R`, the strange characters `IsStrange`;
* shared facts: `shared : HeckeShared R P RC RP` (M: `X1Link`, `RedLink`, track C's `pdeg_cls`,
  `dia_cls`, `redP_cls`, `RatCuspLink`), `picDia` (M), `strange_even` (M, definition),
  `strange_orders` (E/F, `[DSt, Table 2]`), `lem_finite_gen` (E, `lem:finite`, Kato),
  `J1_finite` (E, `[DKSS, Proposition 3.1]`);
* the new data `T : HeckeOps P F` (`T_q` for odd `q`) and the new facts `HeckeNew`: `c0_rat`,
  `Tq_cls`, `A_def`, `red_Tq`, `A_dia`, `principal_of_cls` (M); `torsion_b` (E, `lem:torsion` b)
  for odd `q`), `Tq_rat` (E, `lem:torsion` c) at the rational cusps).

`heckeLemma_of : HeckeInputs R H → HeckeLemma R H` proves all five fields of track A's
`HeckeLemma` (`hecke_finite`, `hecke_aug0`, `hecke_101`, `hecke_61`, `hecke_97`).

`HeckeInputs.ofStab` (`Local4.lean`) builds `HeckeInputs R H` from A2's `StabInputs X F R` (sharing
all its models and facts), `hX`, `hR`, `T` and `HeckeNew`.
-/



/-- The inputs of `lem:hecke`, over the shared models. Categories: (E) external theorem, (M) model
comparison, (F) finite evidence. -/
structure HeckeInputs {X : X1Model} {F : F2Model} (R : RedModel X F) (H : HeckeF2 F) : Type 1 where
  /-- Abstract data: divisor classes over `ℚ` (track C's model). -/
  P : X1Pic X
  /-- Abstract data: the rational cusps (track C's model). -/
  RC : RatCusps X
  /-- Abstract data: divisor classes on `X₁(p)_{𝔽₂}` and the reduction of classes (track C). -/
  RP : X1RedPic P R
  /-- Abstract data: the strange characters. -/
  IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop
  /-- Abstract data (new): the Hecke correspondences `T_q` for odd `q`, over `ℚ`, on `Pic p`, and
  over `𝔽₂`. -/
  T : HeckeOps P F
  /-- (M) the facts of the shared models used (`X1Link`, `RedLink`, `pdeg_cls`, `dia_cls`,
  `redP_cls`, `RatCuspLink`). -/
  shared : HeckeShared R P RC RP
  /-- (M) `⟨1⟩ = 1`, `⟨ab⟩ = ⟨a⟩⟨b⟩` on `Pic p` (track C's `X1PicDia`). -/
  picDia : X1PicDia P
  /-- (M, definition) strange characters are even. -/
  strange_even : ∀ p (χ : DirichletCharacter ℂ p), IsStrange p χ → χ.Even
  /-- (E/F) `[DSt, Proposition 5.2 and Table 2]` (as in `StabInputs`). -/
  strange_orders : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
    (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
      n ∈ (strangeRaw.lookup p).getD []
  /-- (E) `lem:finite` for `H` trivial, general form (Kato). -/
  lem_finite_gen : LemFiniteGen P IsStrange
  /-- (E) `lem:finite`, last sentence (`[DKSS, Proposition 3.1]`). -/
  J1_finite : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (P.J p).Finite
  /-- (E, M) the new facts: `c0_rat`, `Tq_cls`, `A_def`, `red_Tq`, `A_dia`, `principal_of_cls`
  (M); `torsion_b`, `Tq_rat` (E). -/
  new : HeckeNew R H P RC RP T

namespace HeckeInputs

variable {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F} (I : HeckeInputs R H)

/-- `lem:hecke` for any `α` with `α J₁(p)(ℚ)` finite (`hecke_core`). -/
theorem principal_of_finite {d p : ℕ} (w : PointOfOrder d p) (hp : p.Prime) (h5 : 5 ≤ p)
    {a : ℕ} (ha : ¬ p ∣ a) (α : List (ℤ × ℕ)) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hfin : (alphaQ I.P p a α '' I.P.J p).Finite) :
    H.Principal (H.alphaDiv a α q (R.Zfull w)) :=
  hecke_core I.shared I.new hp h5 w ha α hq hq2 hqp hfin

/-- The order of a strange character at `p < 10^5` is in `[DSt, Table 2]`. -/
theorem strange_order {p : ℕ} (hp : p.Prime) (hlt : p < 10 ^ 5) {χ : DirichletCharacter ℂ p}
    (hχ : I.IsStrange p χ) : orderOf χ ∈ (strangeRaw.lookup p).getD [] :=
  (I.strange_orders p hp hlt (orderOf χ)).mp ⟨χ, hχ, rfl⟩

end HeckeInputs

set_option maxRecDepth 10000 in
/-- (F) The non-strange primes of Table 4: primes `5 ≤ p < 10^5` not in `[DSt, Table 2]`. -/
theorem nonstrange_facts : ∀ p ∈ allLocalPrimes, p ≠ 61 → p ≠ 97 → p ≠ 101 →
    p.Prime ∧ 5 ≤ p ∧ p < 10 ^ 5 ∧ (strangeRaw.lookup p).getD [] = [] := by
  decide

theorem prime_of_mem_finite {p : ℕ} (hp : p = 41 ∨ p = 47 ∨ p = 59 ∨ p = 71) :
    p.Prime ∧ 5 ≤ p ∧ p ∈ ([41, 47, 59, 71] : List ℕ) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by simp⟩

theorem coprime_of_isDiamondOrder {p a k : ℕ} (hp : p.Prime) (h : IsDiamondOrder p a k) :
    Nat.Coprime a p := by
  obtain ⟨hk, hmod, -⟩ := h
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hpa
  have h0 : a ^ k % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hpa (Nat.pos_iff_ne_zero.mp hk))
  have h2 := hp.two_le
  rcases hmod with h1 | h1 <;> omega

theorem not_dvd_of_coprime {a p : ℕ} (hp : p.Prime) (ha : Nat.Coprime a p) : ¬ p ∣ a :=
  (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.symm ha)

/-- **`HeckeLemma` from `HeckeInputs`**: all five fields of track A's `HeckeLemma` (`lem:hecke`
for the `α` of Table `alpha`), by the paper's proof (`hecke_core`) and `lem:finite` with the
character computations (`Finite.lean`). -/
theorem heckeLemma_of {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    (I : HeckeInputs R H) : HeckeLemma R H where
  hecke_finite := by
    intro d p w a α q hp ha hq hq2 hqp
    obtain ⟨hpp, h5, hmem⟩ := prime_of_mem_finite hp
    exact I.principal_of_finite w hpp h5 (not_dvd_of_coprime hpp ha) α hq hq2 hqp
      ((I.J1_finite p hmem).image _)
  hecke_aug0 := by
    intro d p w a α q hp h61 h97 h101 ha hsum hq hq2 hqp
    obtain ⟨hpp, h5, hlt, hnone⟩ := nonstrange_facts p hp h61 h97 h101
    have hpa := not_dvd_of_coprime hpp ha
    refine I.principal_of_finite w hpp h5 hpa α hq hq2 hqp
      (alphaQ_finite I.lem_finite_gen I.picDia hpp h5 hpa α hsum ?_)
    intro χ hχ
    have := I.strange_order hpp hlt hχ
    rw [hnone] at this
    simp at this
  hecke_101 := by
    intro d w a q ha hq hq2 hqp
    have hpp : Nat.Prime 101 := by norm_num
    have hpa := not_dvd_of_coprime hpp (coprime_of_isDiamondOrder hpp ha)
    refine I.principal_of_finite w hpp (by norm_num) hpa _ hq hq2 hqp
      (alphaQ_finite I.lem_finite_gen I.picDia hpp (by norm_num) hpa _ (by decide) ?_)
    intro χ hχ
    have hord : orderOf χ = 10 := by
      have := I.strange_order hpp (by norm_num) hχ
      have hl : (strangeRaw.lookup 101).getD [] = [10] := by decide
      rw [hl, List.mem_singleton] at this
      exact this
    exact charSum_101 (prim101 ha (I.strange_even 101 χ hχ) hord)
  hecke_61 := by
    intro d w a q ha hq hq2 hqp
    have hpp : Nat.Prime 61 := by norm_num
    have : Fact (Nat.Prime 61) := ⟨hpp⟩
    have hpa := not_dvd_of_coprime hpp (coprime_of_isDiamondOrder hpp ha)
    refine I.principal_of_finite w hpp (by norm_num) hpa _ hq hq2 hqp
      (alphaQ_finite I.lem_finite_gen I.picDia hpp (by norm_num) hpa _ (by decide) ?_)
    intro χ hχ
    have hord : orderOf χ = 6 := by
      have := I.strange_order hpp (by norm_num) hχ
      have hl : (strangeRaw.lookup 61).getD [] = [6] := by decide
      rw [hl, List.mem_singleton] at this
      exact this
    have h6 := chi_pow_orderOf χ hpa
    rw [hord] at h6
    exact charSum_61 h6
  hecke_97 := by
    intro d w α a q hα ha hq hq2 hqp
    have hpp : Nat.Prime 97 := by norm_num
    have hpa := not_dvd_of_coprime hpp (coprime_of_isDiamondOrder hpp ha)
    have hsum : (α.map (·.1)).sum = 0 := by
      simp only [alphas97, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl <;> decide
    refine I.principal_of_finite w hpp (by norm_num) hpa α hq hq2 hqp
      (alphaQ_finite I.lem_finite_gen I.picDia hpp (by norm_num) hpa α hsum ?_)
    intro χ hχ
    have hord : orderOf χ = 12 := by
      have := I.strange_order hpp (by norm_num) hχ
      have hl : (strangeRaw.lookup 97).getD [] = [12] := by decide
      rw [hl, List.mem_singleton] at this
      exact this
    exact charSum_97 (prim97 ha (I.strange_even 97 χ hχ) hord) hα

end Paper57.Stage2.Hecke
