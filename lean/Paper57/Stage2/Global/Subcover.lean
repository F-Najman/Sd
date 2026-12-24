import Paper57.Stage2.Global.Core2
import Paper57.Stage2.Global.SubcoverChecks
import Paper57.Stage2.Global.Finite
import Paper57.Stage2.Sieve.Reduction

/-!
# Paper 57, Stage 2 (track C): `lem:subcover`, `lem:stabgen` and `prop:subcover`

Manuscript `Overleaf manuscript` (c179ab2): `lem:stabgen` (`sections/02_notation.tex`), `lem:subcover`
and `prop:subcover` (`sections/04_global.tex`).

The proof of `prop:subcover` is split into
* the finite arithmetic (`SubcoverChecks.lean`, by `decide`);
* the **cusp step** `red_ratCusp` (from `lem:subcover`): if the image of a closed point `x` of
  `X₁(p)` on `X_H` has degree `≤ r`, every point of the reduction `x̄` of `x` modulo `2` is an
  `𝔽₂`-rational cusp of `X₁(p)_{𝔽₂}`. Its inputs (`XH2Link`) are the moduli description of the
  points of `X_H` over `𝔽_q` (M, with the Hasse bound (E)), the degree of the non-rational cusps
  (M), and the compatibility of reduction with `X₁(p) → X_H` (M);
* the **descent step** `subcover_descent` (`lem:stabgen` with `ℓ = 2`, `k = 2`,
  `α = (σ - 1)(1 + u)`, and the orbit argument on the rational cusps): if `x̄ = C̄` for a divisor
  `C` of rational cusps, then `ord(σ) ≤ 2 deg x`;
* the assembly `not_mem_S_subcover`, with `prop:DS75` and Mazur (from `GlobalCore2`).

The model of `X₁(p)_{𝔽₂}` and of the reduction of closed points is track A's
(`Paper57.Stage2.Sieve.Divisors`: `F2Model`, `FKind`; `Paper57.Stage2.Sieve.Reduction`:
`RedModel`, `RedLink`).
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve

variable {X : X1Model}

/-! ## Rational cusps -/

/-- The rational cusps of `X₁(p)` (the `Δ(p)`-orbit of `c₀`, defined over `ℚ`). -/
structure RatCusps (X : X1Model) : Type 1 where
  /-- `c` is a rational cusp -/
  IsRat : {p : ℕ} → X.Cl p → Prop

/-- (M) The facts about the rational cusps of `X₁(p)` used below (`sections/02_notation.tex`,
Section 2.1), at one prime `p`. -/
structure RatCuspLink (RC : RatCusps X) {F : F2Model} (R : RedModel X F) (p : ℕ) : Prop where
  /-- rational cusps are cusps -/
  rat_cusp : ∀ c : X.Cl p, RC.IsRat c → X.IsCusp c
  /-- rational cusps have degree `1` -/
  rat_deg : ∀ c : X.Cl p, RC.IsRat c → X.deg c = 1
  /-- `Δ(p)` permutes the rational cusps -/
  rat_dia : ∀ (a : ℕ) (c : X.Cl p), ¬ p ∣ a → RC.IsRat c →
    RC.IsRat (X.dia a c)
  /-- `Δ(p)` acts freely on the rational cusps -/
  rat_free : ∀ (b : ℕ) (c : X.Cl p), ¬ p ∣ b → RC.IsRat c →
    X.dia b c = c → (b % p = 1 ∨ b % p = p - 1)
  /-- the diamond operators (automorphisms) map non-cuspidal points to non-cuspidal points -/
  dia_noncusp : ∀ (a : ℕ) (x : X.Cl p), ¬ p ∣ a →
    ¬ X.IsCusp x → ¬ X.IsCusp (X.dia a x)
  /-- every `𝔽₂`-rational cusp of `X₁(p)_{𝔽₂}` is the reduction of a rational cusp -/
  lift : ∀ y : F.Pt p, F.kind y = FKind.ratCusp →
    ∃ c : X.Cl p, RC.IsRat c ∧ R.red c = {y}

/-! ## Reduction of divisor classes -/

/-- Divisor classes on `X₁(p)_{𝔽₂}` and the reduction map on `Pic`. -/
structure X1RedPic {X : X1Model} (P : X1Pic X) {F : F2Model} (R : RedModel X F) : Type 1 where
  /-- the Picard group of `X₁(p)_{𝔽₂}` -/
  PicF : ℕ → Type
  [grp : ∀ p, AddCommGroup (PicF p)]
  /-- the class of a closed point of `X₁(p)_{𝔽₂}` -/
  clsF : {p : ℕ} → F.Pt p → PicF p
  /-- reduction modulo `2` of divisor classes (via the smooth model over `ℤ_{(2)}`) -/
  redP : (p : ℕ) → P.Pic p →+ PicF p

attribute [instance] X1RedPic.grp

/-- The class of an effective divisor on `X₁(p)_{𝔽₂}`. -/
def X1RedPic.divClsF {P : X1Pic X} {F : F2Model} {R : RedModel X F} (RP : X1RedPic P R) {p : ℕ}
    (Z : Multiset (F.Pt p)) : RP.PicF p := (Z.map RP.clsF).sum

/-- The facts about reduction of classes. -/
structure X1RedPicLink {P : X1Pic X} {F : F2Model} {R : RedModel X F} (RP : X1RedPic P R)
    (p : ℕ) : Prop where
  /-- (M) the reduction of the class of `x` is the class of the reduction `x̄` -/
  redP_cls : ∀ x : X.Cl p, RP.redP p (P.cls x) = RP.divClsF (R.red x)
  /-- (E) `lem:torsion` d) (`[NNWZZ, Theorem 1.6]`): reduction modulo `2` is injective on
  `J₁(p)(ℚ)_tors` -/
  red_inj : ∀ c ∈ P.J p, IsOfFinAddOrder c → RP.redP p c = 0 → c = 0

/-! ## `X_H` modulo `2` -/

/-- The closed points of `X_H` modulo `2` (all of them, with their kind as in `FKind`:
`ordinary`/`supersingular` for the non-cuspidal points), the reduction of closed points of `X_H`
and the quotient map `X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points. -/
structure XH2 {G : X1Geom X} (Q : X1Quot G) (F : F2Model) : Type 1 where
  /-- closed points of `(X_H)_{𝔽₂}` -/
  Pt : ℕ → Type
  /-- their kind -/
  kind : {p : ℕ} → Pt p → FKind
  /-- their degree over `𝔽₂` -/
  deg : {p : ℕ} → Pt p → ℕ
  /-- reduction of a closed point of `X_H` over `ℚ` (an effective divisor) -/
  red : {p : ℕ} → (Q.XH p).Cl → Multiset (Pt p)
  /-- the quotient map modulo `2` on closed points -/
  pi : {p : ℕ} → F.Pt p → Pt p

/-- The facts about `X_H` modulo `2` used in the cusp step, at one prime `p`, where `h = #H`. -/
structure XH2Link {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (R : RedModel X F) (M : XH2 Q F)
    (p h : ℕ) : Prop where
  /-- (M) closed points have positive degree -/
  deg_pos : ∀ z : M.Pt p, 0 < M.deg z
  /-- (M) reduction preserves degree -/
  red_deg : ∀ z : (Q.XH p).Cl,
    ((M.red z).map M.deg).sum = (Q.XH p).deg z
  /-- (M) reduction commutes with `X₁(p) → X_H` (`[LL, Corollary 4.10]`: the quotient map extends
  to the smooth models over `ℤ_{(2)}`): the points of `x̄` lie over points of `π(x)‾` -/
  red_over : ∀ (x : X.Cl p), ∀ y ∈ R.red x, M.pi y ∈ M.red (Q.piH p x)
  /-- (M) the points of `X₁(p)_{𝔽₂}` above the reductions of the rational cusps of `X_H` are the
  `𝔽₂`-rational cusps -/
  above_rat : ∀ y : F.Pt p, M.kind (M.pi y) = FKind.ratCusp →
    F.kind y = FKind.ratCusp
  /-- (O/M, the moduli step of the paper's `lem:subcover`, with the positivity of the degree form
  on `End(E)` (E); the arithmetic is proved in `SubcoverChecks`) the proof of `lem:subcover`: a
  non-cuspidal closed point `z` of degree `j` of `(X_H)_{𝔽₂}` gives an `𝔽_q`-point, `q = 2^j`,
  the image of some `(E, P)`; as `j(E)` lies in the residue field `𝔽_q` of `z`, `E` can be taken
  over `𝔽_q`, and `(E, F(P)) ≅ (E, bP)` for some `b ∈ H̃` (`F` the `q`-power Frobenius), i.e.
  `εF(P) = bP` for an automorphism `ε`; the endomorphism `εF` has degree `q`, so it satisfies
  `(εF)² - t εF + q = 0` with `t² ≤ 4q`, and applying this to `P` gives
  `b² - t b + q ≡ 0 (mod p)` -/
  frob : ∀ z : M.Pt p,
    (M.kind z = FKind.ordinary ∨ M.kind z = FKind.supersingular) →
      ∃ (b : ℕ) (t : ℤ), b < p ∧ b ^ (2 * h) % p = 1 ∧ t ^ 2 ≤ 4 * 2 ^ M.deg z ∧
        ((b : ℤ) ^ 2 - t * b + 2 ^ M.deg z) % (p : ℤ) = 0
  /-- (M) the non-rational cusps of `X₁(p)` form one `Δ(p)`-orbit on which Frobenius at `2` acts as
  `⟨2⟩^{±1}`, so the closed points of `(X_H)_{𝔽₂}` they reduce to have degree `k` with
  `2^k ∈ H̃` -/
  cusp_deg : ∀ z : M.Pt p, M.kind z = FKind.nonRatCusp →
    (2 ^ M.deg z) ^ (2 * h) % p = 1

/-! ## The cusp step -/

/-- The cusp step of `prop:subcover` (with `lem:subcover`): for the data of `subcoverData`, if the
image of a closed point `x` of `X₁(p)` on `X_H` has degree `≤ r`, then `x̄` is supported on the
`𝔽₂`-rational cusps. -/
theorem red_ratCusp {G : X1Geom X} {Q : X1Quot G} {F : F2Model} {R : RedModel X F} {M : XH2 Q F}
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ subcoverData) {h : ℕ} (hM : XH2Link R M t.2.1 h)
    (hh : h = t.2.2.1) (x : X.Cl t.2.1) (hx : (Q.XH t.2.1).deg (Q.piH t.2.1 x) ≤ t.2.2.2.1) :
    ∀ y ∈ R.red x, F.kind y = FKind.ratCusp := by
  obtain ⟨hp, -, -, h5, -, -, -, hr3, -⟩ := num_check t ht
  intro y hy
  have hz := hM.red_over x y hy
  set z := M.pi y
  -- `deg z ≤ r`
  have hdz : M.deg z ≤ t.2.2.2.1 := by
    have h1 : M.deg z ≤ ((M.red (Q.piH t.2.1 x)).map M.deg).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hz)
    rw [hM.red_deg] at h1
    omega
  have hz1 := hM.deg_pos z
  have hj : M.deg z ∈ List.range' 1 t.2.2.2.1 := by
    rw [List.mem_range'_1]; omega
  rcases hk : M.kind z with _ | _ | _ | _
  · -- ordinary: excluded by `frob_check`
    obtain ⟨b, s, hb, hbH, hs, hdiv⟩ := hM.frob z (Or.inl hk)
    rw [hh] at hbH
    have hs6 : -6 ≤ s ∧ s ≤ 6 := by
      have : (2 : ℤ) ^ M.deg z ≤ 8 := by
        calc (2 : ℤ) ^ M.deg z ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 8 := by norm_num
      constructor <;> nlinarith
    have := frob_check t ht (M.deg z) hj b hb hbH (s + 6).toNat (by omega)
      (by rw [show ((s + 6).toNat : ℤ) - 6 = s by omega]; exact hs)
    rw [show ((s + 6).toNat : ℤ) - 6 = s by omega] at this
    exact absurd hdiv this
  · -- supersingular: excluded by `frob_check`
    obtain ⟨b, s, hb, hbH, hs, hdiv⟩ := hM.frob z (Or.inr hk)
    rw [hh] at hbH
    have hs6 : -6 ≤ s ∧ s ≤ 6 := by
      have : (2 : ℤ) ^ M.deg z ≤ 8 := by
        calc (2 : ℤ) ^ M.deg z ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 8 := by norm_num
      constructor <;> nlinarith
    have := frob_check t ht (M.deg z) hj b hb hbH (s + 6).toNat (by omega)
      (by rw [show ((s + 6).toNat : ℤ) - 6 = s by omega]; exact hs)
    rw [show ((s + 6).toNat : ℤ) - 6 = s by omega] at this
    exact absurd hdiv this
  · -- an `𝔽₂`-rational cusp of `X_H`: `y` is an `𝔽₂`-rational cusp
    exact hM.above_rat y hk
  · -- a non-rational cusp: excluded by `cusp_check`
    have := hM.cusp_deg z hk
    rw [hh] at this
    exact absurd this (cusp_check t ht (M.deg z) hj)

end Paper57.Stage2.Global

/-! ## The descent step (`lem:stabgen` with `ℓ = 2`, `k = 2`, and the orbit argument) -/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve

variable {X : X1Model}

/-- `α = (σ - 1)(1 + u) = σ + σu - 1 - u` on `Pic p`, for `σ = ⟨g⟩` and `u = ⟨v⟩`. -/
def alphaP (P : X1Pic X) (p g v : ℕ) (c : P.Pic p) : P.Pic p :=
  P.diaP p g c + P.diaP p g (P.diaP p v c) - c - P.diaP p v c

theorem alphaP_nsmul (P : X1Pic X) (p g v n : ℕ) (c : P.Pic p) :
    alphaP P p g v (n • c) = n • alphaP P p g v c := by
  simp only [alphaP, map_nsmul, smul_sub, smul_add]

theorem alphaP_sub (P : X1Pic X) (p g v : ℕ) (c c' : P.Pic p) :
    alphaP P p g v (c - c') = alphaP P p g v c - alphaP P p g v c' := by
  simp only [alphaP, map_sub]; abel

/-- A finite set containing all the multiples of `c` forces `c` to be torsion. -/
theorem isOfFinAddOrder_of_finite_multiples {A : Type*} [AddCommGroup A] {S : Set A}
    (hS : S.Finite) {c : A} (h : ∀ n : ℕ, n • c ∈ S) : IsOfFinAddOrder c := by
  rw [← finite_multiples]
  refine hS.subset ?_
  intro z hz
  obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
  exact h n

/-- (M) track A's `RedLink` (`Paper57.Stage2.Sieve.Reduction`), at one prime `p` and with the
guard `p ∤ a`: reduction modulo `2` preserves degree and commutes with `⟨a⟩`. -/
structure RedLinkAt {F : F2Model} (R : RedModel X F) (p : ℕ) : Prop where
  red_deg : ∀ x : X.Cl p, F.divDeg (R.red x) = X.deg x
  red_dia : ∀ (a : ℕ) (x : X.Cl p), ¬ p ∣ a → R.red (X.dia a x) = (R.red x).map (F.dia a)

/-- Track A's `RedLink` gives `RedLinkAt` at every prime. -/
theorem RedLink.toAt {F : F2Model} {R : RedModel X F} (h : RedLink R) (p : ℕ) : RedLinkAt R p :=
  ⟨fun x => h.red_deg x, fun a x _ => h.red_dia a x⟩

theorem divDeg_bind_red {F : F2Model} {R : RedModel X F} {p : ℕ} (hR : RedLinkAt R p)
    (M : Multiset (X.Cl p)) : F.divDeg (M.bind R.red) = X.divDeg M := by
  induction M using Multiset.induction_on with
  | empty => simp [F2Model.divDeg, X1Model.divDeg]
  | cons x M ih => rw [Multiset.cons_bind, F2Model.divDeg_add, ih, hR.red_deg, divDeg_cons]

theorem bind_map_dia {F : F2Model} {R : RedModel X F} {p : ℕ} (hR : RedLinkAt R p) {a : ℕ}
    (ha : ¬ p ∣ a) (M : Multiset (X.Cl p)) : (M.map (X.dia a)).bind R.red = (M.bind R.red).map (F.dia a) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.map_cons, Multiset.cons_bind, Multiset.cons_bind, ih, hR.red_dia a x ha,
      Multiset.map_add]

theorem redP_divCls {P : X1Pic X} {F : F2Model} {R : RedModel X F} {RP : X1RedPic P R}
    {p : ℕ} (hRP : X1RedPicLink RP p) (M : Multiset (X.Cl p)) :
    RP.redP p (P.divCls M) = RP.divClsF (M.bind R.red) := by
  induction M using Multiset.induction_on with
  | empty => simp [X1Pic.divCls, X1RedPic.divClsF]
  | cons x M ih =>
    rw [P.divCls_cons, map_add, ih, hRP.redP_cls, Multiset.cons_bind]
    simp [X1RedPic.divClsF, Multiset.map_add, Multiset.sum_add]

/-- Every effective divisor of `X₁(p)_{𝔽₂}` supported on the `𝔽₂`-rational cusps is the
reduction of a divisor of rational cusps (`C` lifting `C'`). -/
theorem exists_lift {F : F2Model} {R : RedModel X F} {RC : RatCusps X} {p : ℕ}
    (hRC : RatCuspLink RC R p) :
    ∀ Z : Multiset (F.Pt p), (∀ y ∈ Z, F.kind y = FKind.ratCusp) →
      ∃ C : Multiset (X.Cl p), (∀ c ∈ C, RC.IsRat c) ∧ C.bind R.red = Z := by
  intro Z
  induction Z using Multiset.induction_on with
  | empty => intro _; exact ⟨0, by simp, by simp⟩
  | cons y Z ih =>
    intro hZ
    obtain ⟨C, hC, hCZ⟩ := ih (fun y' hy' => hZ y' (Multiset.mem_cons_of_mem hy'))
    obtain ⟨c, hc, hcy⟩ := hRC.lift y (hZ y (Multiset.mem_cons_self y Z))
    refine ⟨c ::ₘ C, ?_, ?_⟩
    · intro c' hc'
      rcases Multiset.mem_cons.mp hc' with rfl | h
      · exact hc
      · exact hC c' h
    · rw [Multiset.cons_bind, hcy, hCZ]; rfl

/-- The descent step of `prop:subcover`. Let `x` be a non-cuspidal closed point of degree `d` of
`X₁(p)` whose reduction `x̄` is the reduction `C̄` of a divisor `C` of rational cusps (`Z = 0`,
`C' = x̄`). Let `σ = ⟨g⟩`, `u = ⟨v⟩`, and suppose that `α J₁(p)(ℚ)` is finite for
`α = (σ - 1)(1 + u)` and `4d < gon`. Then `ord(σ) ≤ 2d`.

Proof: `lem:stabgen` (`ℓ = 2`, `k = 2`, `e = c = d`): `[D - C]` has degree `0`, so `α[D - C]`
lies in the finite group `α J₁(p)(ℚ)` and is torsion; its reduction is `α[D̄ - C̄] = 0`, so it is
`0` (`lem:torsion` d)); the two effective divisors `σD + σuD + C + uC` and `D + uD + σC + σuC`
of degree `4d < gon` are linearly equivalent, hence equal (`lem:closed`). Their cuspidal parts
give `σ(C + uC) = C + uC`. The rational cusps form a free `Δ(p)`-set, so the nonzero divisor
`C + uC` contains a whole `⟨σ⟩`-orbit, of `ord(σ)` distinct rational cusps, and its degree `2d`
is at least `ord(σ)`. -/
theorem subcover_descent {G : X1Geom X} (hG : X1GeomLink G) {P : X1Pic X} (hP : X1PicLink P)
    {F : F2Model} {R : RedModel X F} {RC : RatCusps X} {p : ℕ} (hR : RedLinkAt R p)
    (hRC : RatCuspLink RC R p) {RP : X1RedPic P R} (hRP : X1RedPicLink RP p) {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    {g v : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hg : ¬ p ∣ g) (hv : ¬ p ∣ v)
    (halpha : (alphaP P p g v '' P.J p).Finite)
    {x : X.Cl p} (hnc : ¬ X.IsCusp x) (hgon : 4 * X.deg x < gon p)
    {C : Multiset (X.Cl p)} (hC : ∀ c ∈ C, RC.IsRat c) (hred : R.red x = C.bind R.red) :
    ordDelta p g ≤ 2 * X.deg x := by
  classical
  set d := X.deg x with hd
  have hCdeg : X.divDeg C = d := by
    rw [← divDeg_bind_red hR C, ← hred, hR.red_deg, hd]
  -- the two divisors of `lem:stabgen`
  set D : Multiset (X.Cl p) := {x} with hD
  set αD := D.map (X.dia g) + (D.map (X.dia v)).map (X.dia g) with hαD
  set αC := C.map (X.dia g) + (C.map (X.dia v)).map (X.dia g) with hαC
  set βD := D + D.map (X.dia v) with hβD
  set βC := C + C.map (X.dia v) with hβC
  have hDdeg : X.divDeg D = d := by simp [hD, X1Model.divDeg, hd]
  -- `T = [D] - [C] ∈ J₁(p)(ℚ)`
  set T := P.divCls D - P.divCls C with hT
  have hTJ : T ∈ P.J p := by
    change P.pdeg p T = 0
    rw [hT, map_sub, hP.pdeg_divCls hp h5, hP.pdeg_divCls hp h5, hDdeg, hCdeg, sub_self]
  -- `α T = [αD + βC] - [βD + αC]`
  have hαT : alphaP P p g v T = P.divCls (αD + βC) - P.divCls (βD + αC) := by
    simp only [hT, hαD, hαC, hβD, hβC, P.divCls_add, hP.divCls_map_dia hp h5 hg,
      hP.divCls_map_dia hp h5 hv, alphaP, map_sub]
    abel
  -- `α T` is torsion
  have htor : IsOfFinAddOrder (alphaP P p g v T) := by
    refine isOfFinAddOrder_of_finite_multiples halpha (fun n => ⟨n • T, ?_, alphaP_nsmul P p g v n T⟩)
    change P.pdeg p (n • T) = 0
    rw [map_nsmul, show P.pdeg p T = 0 from hTJ, smul_zero]
  have hdegs : X.divDeg (αD + βC) = 4 * d ∧ X.divDeg (βD + αC) = 4 * d := by
    simp only [hαD, hαC, hβD, hβC, divDeg_add, hP.divDeg_map_dia hp h5 hg,
      hP.divDeg_map_dia hp h5 hv, hDdeg, hCdeg]
    constructor <;> ring
  have hαTJ : alphaP P p g v T ∈ P.J p := by
    change P.pdeg p _ = 0
    rw [hαT, map_sub, hP.pdeg_divCls hp h5, hP.pdeg_divCls hp h5, hdegs.1, hdegs.2, sub_self]
  -- its reduction is `0`, as `D̄ = C̄`
  have hred0 : RP.redP p (alphaP P p g v T) = 0 := by
    rw [hαT, map_sub, redP_divCls hRP, redP_divCls hRP]
    have hDb : D.bind R.red = C.bind R.red := by
      rw [hD, ← hred]; simp
    simp only [hαD, hαC, hβD, hβC, Multiset.add_bind, bind_map_dia hR hg, bind_map_dia hR hv, hDb]
    rw [show ∀ a b c e : Multiset (F.Pt p), a + b + (c + e) = c + e + (a + b) from
      fun a b c e => add_comm _ _, sub_self]
  have hαT0 := hRP.red_inj _ hαTJ htor hred0
  -- the two effective divisors are equal (`lem:closed`)
  have hcls : P.divCls (αD + βC) = P.divCls (βD + αC) := by
    rw [hαT] at hαT0; exact sub_eq_zero.mp hαT0
  have heq := closed hp h5 _ _ (hdegs.1.trans hdegs.2.symm) hcls (by rw [hdegs.1]; exact hgon)
  -- cuspidal parts: `σ(C + uC) = C + uC`
  have hratβ : ∀ c ∈ βC, RC.IsRat c := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact hC c h
    · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp h
      exact hRC.rat_dia v c' hv (hC c' hc')
  have hratα : ∀ c ∈ αC, RC.IsRat c := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp h
      exact hRC.rat_dia g c' hg (hC c' hc')
    · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨c'', hc'', rfl⟩ := Multiset.mem_map.mp hc'
      exact hRC.rat_dia g _ hg (hRC.rat_dia v c'' hv (hC c'' hc''))
  have hncα : ∀ y ∈ αD, ¬ X.IsCusp y := by
    intro y hy
    simp only [hαD, hD, Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hRC.dia_noncusp g x hg hnc
    · exact hRC.dia_noncusp g _ hg (hRC.dia_noncusp v x hv hnc)
  have hncβ : ∀ y ∈ βD, ¬ X.IsCusp y := by
    intro y hy
    simp only [hβD, hD, Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hnc
    · exact hRC.dia_noncusp v x hv hnc
  have hfilt : ∀ (A B : Multiset (X.Cl p)), (∀ y ∈ A, ¬ X.IsCusp y) → (∀ c ∈ B, RC.IsRat c) →
      (A + B).filter X.IsCusp = B := by
    intro A B hA hB
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hA, zero_add,
      Multiset.filter_eq_self.mpr (fun c hc => hRC.rat_cusp c (hB c hc))]
  have hBσ : βC.map (X.dia g) = βC := by
    have h1 := congrArg (Multiset.filter X.IsCusp) heq
    rw [hfilt _ _ hncα hratβ, add_comm βD αC, Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun c hc => hRC.rat_cusp c (hratα c hc)),
      Multiset.filter_eq_nil.mpr hncβ, add_zero] at h1
    calc βC.map (X.dia g) = C.map (X.dia g) + (C.map (X.dia v)).map (X.dia g) := by
          rw [hβC, Multiset.map_add]
      _ = βC := by rw [h1, hαC]
  -- the orbit argument
  have hdpos : 0 < d := (hG.curve_valid hp h5).deg_pos x
  have hcardβ : Multiset.card βC = 2 * d := by
    have h1 : X.divDeg βC = Multiset.card βC := by
      unfold X1Model.divDeg
      rw [Multiset.map_congr rfl (fun c hc => hRC.rat_deg c (hratβ c hc))]
      simp
    rw [← h1, hβC, divDeg_add, hP.divDeg_map_dia hp h5 hv, hCdeg]; ring
  obtain ⟨c, hc⟩ : ∃ c, c ∈ βC := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hmaps : ∀ y ∈ βC.toFinset, X.dia g y ∈ βC.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset] at hy ⊢
    rw [← hBσ]
    exact Multiset.mem_map_of_mem _ hy
  have hper : ∀ y ∈ βC.toFinset, ∀ k, (X.dia g)^[k] y = y ↔ ordDelta p g ∣ k := by
    intro y hy k
    rw [Multiset.mem_toFinset] at hy
    have hgk : ¬ p ∣ g ^ k := fun h => hg (hp.dvd_of_dvd_pow h)
    rw [hG.dia_iterate_cl hp h5 hg y k, ← (ordDelta_spec hp hg).2 k]
    constructor
    · exact hRC.rat_free _ y hgk (hratβ y hy)
    · intro h
      exact hG.dia_pm1_cl hp h5 h y
  obtain ⟨-, horb⟩ := orbitOf_sub_card hmaps hper (Multiset.mem_toFinset.mpr hc)
  have h1 : (orbitOf (X.dia g) (ordDelta p g) c).card ≤ βC.toFinset.card :=
    Finset.card_le_card (orbitOf_sub_card hmaps hper (Multiset.mem_toFinset.mpr hc)).1
  have h2 := Multiset.toFinset_card_le βC
  omega

end Paper57.Stage2.Global

/-! ## `prop:subcover` and `GlobalCore2` -/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve

/-- The inputs of `prop:subcover` beyond `GlobalCoreBase`. -/
structure SubcoverInputs (B : GlobalCoreBase) : Type 1 where
  /-- Abstract data: the closed points of `X₁(p)_{𝔽₂}` (track A's model). -/
  F : F2Model
  /-- Abstract data: reduction modulo `2` of closed points (track A's model). -/
  R : RedModel B.X F
  /-- (M) reduction preserves degree and commutes with `⟨a⟩` (`p ∤ a`), at `p = 97, 101, 193`
  (`RedLinkAt`; implied by track A's `RedLink`, `RedLink.toAt`). -/
  red : ∀ t ∈ subcoverData, RedLinkAt R t.2.1
  /-- Abstract data: the rational cusps. -/
  RC : RatCusps B.X
  /-- (M) see `RatCuspLink`, at `p = 97, 101, 193`. -/
  ratCusp : ∀ t ∈ subcoverData, RatCuspLink RC R t.2.1
  /-- Abstract data: divisor classes on `X₁(p)_{𝔽₂}` and reduction of classes. -/
  RP : X1RedPic B.P R
  /-- (M) reduction of classes; (E) `lem:torsion` d). See `X1RedPicLink`, at `p = 97, 101,
  193`. -/
  redPic : ∀ t ∈ subcoverData, X1RedPicLink RP t.2.1
  /-- Abstract data: `X_H` modulo `2`, for the `H` of `B.Q` (of order `(p-1)/(2 str(p))`). -/
  M : XH2 B.Q F
  /-- (M, E) the inputs of `lem:subcover`, see `XH2Link`, at `p = 97, 101, 193`, with
  `h = (p-1)/(2 str(p)) = #H`. -/
  xh2 : ∀ t ∈ subcoverData,
    XH2Link R M t.2.1 ((t.2.1 - 1) / (2 * strOf t.2.1 (B.IsStrange t.2.1)))

namespace GlobalCoreBase

/-- `α J₁(p)(ℚ)` is finite for `α = (σ - 1)(1 + u)`, `u = σ^e`, at the three primes, from
`lem:finite` (general form): `α` kills the trivial character, and a strange character `χ` has
order `2e` (`[DSt, Table 2]`, `strange_orders`), so `χ(u) = χ(σ)^e = -1` (`pow_e_eq_neg_one`)
and `χ(α) = (χ(σ) - 1)(1 + χ(u)) = 0`. -/
theorem alpha_finite (B : GlobalCoreBase) {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ subcoverData) :
    (alphaP B.P t.2.1 t.2.2.2.2.1 (t.2.2.2.2.1 ^ t.2.2.2.2.2) '' B.P.J t.2.1).Finite := by
  obtain ⟨hp, hlt, -, h5, -⟩ := num_check t ht
  obtain ⟨hg, -⟩ := gen_check t ht
  obtain ⟨hlist, he⟩ := strange_order_check t ht
  have : Fact t.2.1.Prime := ⟨hp⟩
  set p := t.2.1
  set g := t.2.2.2.2.1
  set e := t.2.2.2.2.2
  have hv : ¬ p ∣ g ^ e := fun h => hg (hp.dvd_of_dvd_pow h)
  have hgv : ¬ p ∣ g * g ^ e := not_dvd_mul hp hg hv
  set α : ℕ →₀ ℤ := Finsupp.single g 1 + Finsupp.single (g * g ^ e) 1 - Finsupp.single 1 1 -
    Finsupp.single (g ^ e) 1 with hα
  have hact : B.P.act p α = alphaP B.P p g (g ^ e) := by
    funext c
    rw [hα, act_sub, act_sub, act_add, act_single, act_single, act_single, act_single,
      B.picDia.diaP_mul hp h5 g (g ^ e) c hg hv, B.picDia.diaP_one hp h5]
    simp only [one_smul, alphaP]
  have hsupp : ∀ a ∈ α.support, ¬ p ∣ a := by
    intro a ha
    have h1 := Finsupp.support_sub ha
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have h2 := Finsupp.support_sub h1
      rcases Finset.mem_union.mp h2 with h2 | h2
      · have h3 := Finsupp.support_add h2
        rcases Finset.mem_union.mp h3 with h3 | h3
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h3)]; exact hg
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h3)]; exact hgv
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
        exact fun h1 => by have := Nat.le_of_dvd one_pos h1; omega
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact hv
  have hsum : (α.sum fun _ n => n) = 0 := by
    rw [hα, coeffSum_sub, coeffSum_sub, coeffSum_add, coeffSum_single, coeffSum_single,
      coeffSum_single, coeffSum_single]
    norm_num
  have hchar : ∀ χ, B.IsStrange p χ → charEval χ α = 0 := by
    intro χ hχ
    have hord : orderOf χ = 2 * e := by
      have := (B.strange_orders p hp hlt (orderOf χ)).mp ⟨χ, hχ, rfl⟩
      rw [hlist] at this
      simpa using this
    have hgen := gen_surj_check t ht
    have hpow := pow_e_eq_neg_one hg hgen (B.strange_even p χ hχ) hord he
    rw [hα, charEval_sub, charEval_sub, charEval_add, charEval_single, charEval_single,
      charEval_single, charEval_single]
    push_cast
    rw [map_mul, map_pow, hpow, map_one]
    ring
  have := B.lem_finite_gen p hp h5 α hsupp hsum hchar
  rwa [hact] at this

/-- `prop:subcover` for one row `(d, p, h, r, σ, e)` of `subcoverData`: `p ∉ S(d)`.

Proof (the paper's): the closed point `x` of a point of order `p` over a field of degree `d` has
degree `d' ∣ d`; by `prop:DS75` (with `[DSt, Table 2]`), `h ∣ d'`, and `d' = h` would give a
rational point on `X₀(p)` (Mazur), so `d' = d` and the image of `x` on `X_H` has degree `r`. By the
cusp step, `x̄` is supported on the `𝔽₂`-rational cusps, so `x̄ = C̄` for a divisor `C` of rational
cusps, and the descent step gives `(p-1)/2 = ord(σ) ≤ 2d`, which is false. -/
theorem not_mem_S_subcover (B : GlobalCoreBase) (SI : SubcoverInputs B)
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ subcoverData) : t.2.1 ∉ S t.1 := by
  obtain ⟨hp, hlt, hdpos, h5, -, hh, hdr, -, hgon4, h2d, h720, h3d, hmaz, hdiv⟩ := num_check t ht
  obtain ⟨hg, hgord⟩ := gen_check t ht
  rintro ⟨-, ⟨w⟩⟩
  set x := B.X.pt w
  have hnc := B.link.pt_not_cusp w
  have hdvd := B.link.pt_deg_dvd w
  have hd'le : B.X.deg x ≤ t.1 := Nat.le_of_dvd hdpos hdvd
  have hd'pos : 1 ≤ B.X.deg x := B.link.deg_pos x
  have hstr : strOf t.2.1 (B.IsStrange t.2.1) = strTable t.2.1 := B.str_eq _ hp hlt
  rcases B.DS75 (B.X.deg x) t.2.1 hd'pos hp h5 x hnc rfl with ha | ⟨-, hb⟩ | ⟨hc1, hc2⟩
  · -- a) `p² ≤ 720 d' + 1 ≤ 720 d + 1 < p²`
    have : 720 * B.X.deg x ≤ 720 * t.1 := Nat.mul_le_mul_left _ hd'le
    omega
  · -- b) `p ≤ 3d' + 1 ≤ 3d + 1 < p`
    omega
  · rw [hstr, hh] at hc1 hc2
    rcases hdiv (B.X.deg x) (List.mem_range.mpr (by omega)) hdvd hc1 with h1 | h1
    · -- `d' = h`: the image on `X_H` is a rational point, so `X₀(p)` has one (Mazur)
      rw [h1, Nat.div_self (by omega)] at hc2
      exact hmaz (B.mazur _ hp (image_deg_one B.quot hp h5 ⟨x, hnc, rfl, hc2⟩))
    · -- `d' = d`: the image on `X_H` has degree `r`
      rw [h1, hdr] at hc2
      have hrc := red_ratCusp ht (SI.xh2 t ht) (show (t.2.1 - 1) / (2 * strOf t.2.1 (B.IsStrange t.2.1)) = t.2.2.1 by
        rw [hstr, hh]) x hc2.le
      obtain ⟨C, hC, hCred⟩ := exists_lift (SI.ratCusp t ht) (SI.R.red x) hrc
      have hv : ¬ t.2.1 ∣ t.2.2.2.2.1 ^ t.2.2.2.2.2 := fun h => hg (hp.dvd_of_dvd_pow h)
      have hgon : 4 * B.X.deg x < B.gon t.2.1 := by
        have := B.gon_bound _ hp h5
        rw [h1]; omega
      have := subcover_descent B.geom B.pic (SI.red t ht) (SI.ratCusp t ht) (SI.redPic t ht) B.closed hp h5
        hg hv
        (B.alpha_finite ht) hnc hgon hC hCred.symm
      rw [hgord, h1] at this
      omega

/-- `prop:subcover`: `97 ∉ S(12)`, `101 ∉ S(10)` and `193 ∉ S(16)`. -/
theorem subcover (B : GlobalCoreBase) (SI : SubcoverInputs B) :
    97 ∉ S 12 ∧ 101 ∉ S 10 ∧ 193 ∉ S 16 :=
  ⟨B.not_mem_S_subcover SI (t := (12, 97, 4, 3, 5, 6)) (by simp [subcoverData]),
   B.not_mem_S_subcover SI (t := (10, 101, 5, 2, 2, 5)) (by simp [subcoverData]),
   B.not_mem_S_subcover SI (t := (16, 193, 8, 2, 5, 6)) (by simp [subcoverData])⟩

end GlobalCoreBase

/-- The narrower inputs of Section 4 (apart from `prop:large`): `GlobalCoreBase` and the inputs of
`prop:subcover`. -/
structure GlobalCore2 : Type 1 extends GlobalCoreBase where
  /-- the inputs of `prop:subcover` -/
  sub : SubcoverInputs toGlobalCoreBase

namespace GlobalCore2

/-- `GlobalCore` from the narrower inputs: the fields `S_sub_Snew`, `str_eq`, `str_two_dvd`,
`DS75` (for `d ≤ 79`), `image_deg_one`, `DS41`, `orbits`, `single_orbit`, `rankzero` and
`subcover` are proved. -/
noncomputable def toGlobalCore (I : GlobalCore2) : GlobalCore :=
  I.toGlobalCoreBase.toGlobalCore (I.toGlobalCoreBase.subcover I.sub)

/-- `prop:medium` from the narrower inputs. -/
theorem medium (I : GlobalCore2) {d : ℕ} (h9 : 9 ≤ d) (h22 : d ≤ 22) {p : ℕ} (hp : p.Prime)
    (hlt : p < 10 ^ 5) (hc : p ∉ claimed d) (hl : ¬ IsLocal d p)
    (hx : (d, p) ∉ mediumExceptions) : p ∉ S d :=
  I.toGlobalCore.medium h9 h22 hp hlt hc hl hx

/-- `prop:rankzero` (first sentence, at `41, 47, 59, 71`) from the narrower inputs. -/
theorem rankzero (I : GlobalCore2) :
    ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ d, 3 * d < I.gon p → p ∉ S d :=
  I.toGlobalCoreBase.rankzero

/-- `prop:subcover` from the narrower inputs. -/
theorem subcover (I : GlobalCore2) : 97 ∉ S 12 ∧ 101 ∉ S 10 ∧ 193 ∉ S 16 :=
  I.toGlobalCoreBase.subcover I.sub

end GlobalCore2

end Paper57.Stage2.Global
