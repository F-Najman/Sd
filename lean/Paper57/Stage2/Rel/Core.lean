import Paper57.Stage2.Stab.Local3
import Paper57.Stage2.Rel.Table

/-!
# Paper 57, Stage 2, track A5: `lem:relD`, `prop:53`, `(22, 61)` of `prop:cusps`, `lem:Y73`,
`lem:Y89` and the last step of `prop:nonordinary`

Paper (`Overleaf manuscript` c179ab2): `sections/02_notation.tex` (`lem:fi`, `lem:relative`, `lem:relD`
and the paragraph after it), `sections/06_exceptions.tex` (`prop:53`, `lem:Y73`, `lem:Y89`,
`prop:nonordinary`), `sections/05_local.tex` (`prop:cusps`).

Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison,
(F) finite computational evidence.

This module imports `Stab.Local3` (A2) and the generated `Rel.Table` only, so that it sits at the
depth of A4's `FI.Core` (Lake's traces grow by a factor of about `2.5` per import level). The one
step that uses A4's `lem:fi` b) (`LemFIb`, the case `Z = 0` of `prop:53` without a full orbit) is
the hypothesis `NoOrbitFI53` here, proved in `Rel/Local6.lean` (`noOrbitFI53_of`), which imports
`FI.Core`.

* `RelData Q F` (abstract data): for a prime `p` and a key `k` (`Table.relKeys`): the quotient
  `Y = X₁(p)/H'` (closed and geometric points, as a `GCurve`), the pullback `π^*` of closed points of
  `Y` to effective divisors of `X₁(p)` over `ℚ`, the map `Y → X₀(p)` (to C's `Q.X0 p`), and the
  predicate `RankCond p k d r x̄ R̄` (the rank condition of `lem:relD` for `L = R + π^*Y^{(r)}`).
* `RelLink` (M): `Y` and `Y → X₀(p)` are valid, `π^*` of a cusp is supported on cusps.
* `RelD` (E/O): `lem:relD` (with `lem:relative`), in its rational form.
* `Rec53`, `Rec61` (F): the records of `degree21/verify53_q3.py` and
  `degree22/check_relative_all.log` line 12.
* Proved: `rel_exclusion` (the common last step), `prop_53_of` (= the field `prop_53`),
  `cusps61_22_of` (= A4's residual field `cusps61_22`), `nonordinary_Y_of` (= the field
  `nonordinary_Y`, from (O) `lem:Y73`, `lem:Y89`).
-/

namespace Paper57.Stage2.Rel

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab

/-! ## The data and `lem:relD` -/

/-- Abstract data for `lem:relD` on `X = X₁(p)`, over C's quotient model `Q` (for `X₀(p)`). For a
prime `p` and a key `k` of `relKeys` (the subgroup `H' ⊆ Δ(p)`, the tuple `t` and the degree `d`
of that computation; for other keys the data are junk, never used): -/
structure RelData {X : X1Model} {G : X1Geom X} (Q : X1Quot G) (F : F2Model) : Type 1 where
  /-- the quotient `Y = X₁(p)/H'` (closed points, cusps, geometric points, Galois action) -/
  Y : ℕ → ℕ → GCurve G.Γ
  /-- `π^* y` for a closed point `y` of `Y` (`π : X₁(p) → Y`): an effective divisor of `X₁(p)` over
  `ℚ` (of degree `#H' · deg y`; only its support is used) -/
  pull : {p k : ℕ} → (Y p k).Cl → Multiset (X.Cl p)
  /-- the map `Y → X₀(p)` (to C's `X₀(p)`) -/
  toX0 : ∀ p k, GMap (Y p k) (Q.X0 p)
  /-- **the rank condition** of `lem:relD` for `f = f_{t,d}` (`t` of the key `k`) at
  `x̄ ∈ X₁(p)^{(d)}(𝔽₂)`, with `L = R + π^*Y^{(r)}` near `x̄`, where `R` is a rational cuspidal
  divisor with reduction `R̄ ≤ x̄`: `L` is smooth at `x̄` (`H'` acts freely, or tamely, on the
  support of `x̄ - R̄`) and the kernel of the tangent map of `f_{𝔽₂}` at `x̄` is the tangent space
  of `L_{𝔽₂}` (for `r = 0`: `f` is a formal immersion at `x̄`) -/
  RankCond : (p k d r : ℕ) → Multiset (F.Pt p) → Multiset (F.Pt p) → Prop

/-- (M) The facts about the quotients `Y` used below, for primes `p ≥ 5`. -/
structure RelLink {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F) :
    Prop where
  /-- closed points of `Y` are Galois orbits of geometric points -/
  Y_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ k, (RD.Y p k).Valid
  /-- `Y → X₀(p)` is a morphism over `ℚ` (cusps pull back to cusps) -/
  toX0_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ k, (RD.toX0 p k).Valid
  /-- the points above a cusp of `Y` are cusps of `X₁(p)` -/
  pull_cusp : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (k : ℕ) (y : (RD.Y p k).Cl), (RD.Y p k).IsCusp y →
    ∀ x ∈ RD.pull y, X.IsCusp x

/-- (E/O) **`lem:relD`** (with `lem:relative`, the integral form of Siksek's relative symmetric
Chabauty), at the keys of `relKeys`, for `L = R + π^*Y^{(r)}` with `R` rational cuspidal, in its
rational form: if the rank condition holds at `x̄`, every effective divisor `D` of degree `d` over
`ℚ` reducing to `x̄` is `R + π^*E` for an effective divisor `E` of degree `r` of `Y` over `ℚ`.

Folded in (documented, not separate fields): the premises of `lem:relD` at these keys ((E):
`t(J₁(p)(ℚ))` is finite and reduction is injective on it, by `lem:finite` and `lem:torsion` b);
`f` vanishes on `L`, as `t` kills `π^*J_Y` and `t[R - d c₀] = 0` by `lem:torsion` c), the paragraph
after `lem:relD`), and the step from `E ∈ Y^{(r)}(W)` to `E` over `ℚ` (`π^*E = D - R` is rational,
so `π_*(D - R) = #H' · E` is, so `E` is Galois-invariant; the paper does this for `r = 1` in the
proof of `prop:53`). -/
def RelD {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F)
    (R : RedModel X F) (RC : RatCusps X) : Prop :=
  ∀ {p k d r : ℕ}, (p, k) ∈ relKeys → ∀ Rd : Multiset (X.Cl p), (∀ c ∈ Rd, RC.IsRat c) →
    ∀ xbar : Multiset (F.Pt p), RD.RankCond p k d r xbar (Rd.bind R.red) →
      ∀ D : Multiset (X.Cl p), X.divDeg D = d → D.bind R.red = xbar →
        ∃ E : Multiset (RD.Y p k).Cl, (E.map (RD.Y p k).deg).sum = r ∧ D = Rd + E.bind RD.pull

/-! ## The records -/

/-- (F) The records at `53` (`degree21/verify53_q3.py`, `verify53_q3.log` lines 2–3, `t = (⟨10⟩ -
1)A₃`, `H' = ⟨10⟩` of order `13`, `d = 21`, `r = 1`), for the two orbits `orb false`, `orb true` of
`⟨10⟩` on the `26` `𝔽₂`-rational cusps of `X₁(53)_{𝔽₂}` (the even and the odd powers of the
generator). The archive checks the dominating multiplicity profiles (`profile_kernels.profiles`,
largest multiplicity moved to `c₀`); the step to all divisors (`Δ(53)` commutes with `t` and
permutes the rational cusps and the two orbits, (M)) is folded into the record. -/
structure Rec53 {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F)
    (orb : Bool → Multiset (F.Pt 53)) : Prop where
  /-- (F) the orbits consist of `𝔽₂`-rational cusps -/
  orb_rat : ∀ i, ∀ c ∈ orb i, F.kind c = FKind.ratCusp
  /-- (F) each orbit has degree `13` -/
  orb_deg : ∀ i, F.divDeg (orb i) = 13
  /-- (F) `C_21` (line 3), the profiles containing a full orbit: the rank condition at
  `F + R̄`, `F` an orbit, `R̄` rational cuspidal of degree `8` -/
  rank_orb : ∀ i (Rb : Multiset (F.Pt 53)), (∀ c ∈ Rb, F.kind c = FKind.ratCusp) →
    F.divDeg Rb = 8 → RD.RankCond 53 key53 21 1 (orb i + Rb) Rb
  /-- (F) `SS_13 + C_8` (line 2): the rank condition at `SS₁₃ + R̄`, `R̄` rational cuspidal of
  degree `8` (the `13` geometric points of `SS₁₃` form one fibre of `π`; `SS₁₃` is the unique
  supersingular closed point of degree `13`, census, so the record is stated for every such point) -/
  rank_ss : ∀ s : F.Pt 53, F.kind s = FKind.supersingular → F.deg s = 13 →
    ∀ Rb : Multiset (F.Pt 53), (∀ c ∈ Rb, F.kind c = FKind.ratCusp) → F.divDeg Rb = 8 →
      RD.RankCond 53 key53 21 1 ({s} + Rb) Rb

/-- (F) The record at `(22, 61)` (`degree22/check_relative_all.log` line 12,
`S22_RELATIVE_CASE_FINISHED full_cusps61_sharp PASS 31060`; case `('full_cusps61_sharp', 22, 0, 0,
1, 4)`: degree `22` on the `30` rational cusps, one group = all `30` rational cusps, so
`H' = Δ(61)`, `π : X₁(61) → X₀(61)` of degree `30 > 22`, `r = 0`, `L = {R}`): every relation of the
cotangent vectors not coming from the full fibre has cost `> 22`, i.e. the rank condition with
`r = 0` (a formal immersion) at every sum `x̄` of rational cusps of degree `22`, `R̄ = x̄`. The
archive checks dominating profiles (cap `4`); the step to all divisors ((M), `Δ(61)`-symmetry and
domination) is folded into the record. -/
def Rec61 {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F) : Prop :=
  ∀ xbar : Multiset (F.Pt 61), (∀ c ∈ xbar, F.kind c = FKind.ratCusp) → F.divDeg xbar = 22 →
    RD.RankCond 61 key61 22 0 xbar xbar

/-- The case of `prop:53` handled by `lem:fi` b) (A4's `LemFIb`): no trace divisor of degree
`d ≤ 21` at `53` has its reduction below a sum `x̄` of rational cusps of degree `21` containing no
full orbit. **Not an input of `RelInputs`**: proved in `Rel/Local6.lean` (`noOrbitFI53_of`) from
`LemFIb`, `FIMono`, the premise at `key53` (E) and the record `FI53` (F, `verify53_q3.log` line 3). -/
def NoOrbitFI53 (X : X1Model) (F : F2Model) (R : RedModel X F) (orb : Bool → Multiset (F.Pt 53)) :
    Prop :=
  ∀ xbar : Multiset (F.Pt 53), (∀ c ∈ xbar, F.kind c = FKind.ratCusp) → F.divDeg xbar = 21 →
    (∀ i, ¬ orb i ≤ xbar) → ∀ {d : ℕ} (w : PointOfOrder d 53), R.Dbar w ≤ xbar → False

/-! ## Finite facts (kernel) -/

theorem relKeys_53 : ((53 : ℕ), key53) ∈ relKeys := by decide
theorem relKeys_61 : ((61 : ℕ), key61) ∈ relKeys := by decide
theorem not_mazur_53 : (53 : ℕ) ∉ mazurPrimes := by decide
theorem not_mazur_61 : (61 : ℕ) ∉ mazurPrimes := by decide
/-- `D̄ + B̄` (degree `21`) contains at most one fibre of degree `13` of `π`. -/
theorem fibre_count : 21 < 2 * 13 := by decide
/-- `⟨10⟩` has order `13` in `Δ(53) = (ℤ/53)^×/±1`. -/
theorem ord_53_10 : ordDelta 53 10 = 13 := by decide
theorem ord_73_2 : ordDelta 73 2 = 9 := by decide
theorem ord_89_2 : ordDelta 89 2 = 11 := by decide

/-! ## The common last step -/

section Common

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

theorem le_sum_of_mem' {α : Type*} {f : α → ℕ} {s : Multiset α} {a : α} (h : a ∈ s) :
    f a ≤ (s.map f).sum :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem f h)

/-- **The last step of `prop:53` and of the case `(22, 61)`**: if `D + B = R + π^*E` with `R`
rational cuspidal and `deg E ≤ 1`, then the closed point of the witness lies on `R` (a cusp) or
above a point `y` of `E` of degree `1`; if `y` is a cusp, so is the closed point; otherwise the
image of `y` on `X₀(p)` is a non-cuspidal rational point, so `p` is one of Mazur's primes. -/
theorem rel_exclusion (S : StabInputs X F R) {RD : RelData S.Q F} (hL : RelLink RD)
    (hX : X1Link X) {p k d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hmaz : p ∉ mazurPrimes)
    (w : PointOfOrder d p) (B Rd : Multiset (X.Cl p)) (hRd : ∀ c ∈ Rd, S.RC.IsRat c)
    (E : Multiset (RD.Y p k).Cl) (hE : (E.map (RD.Y p k).deg).sum ≤ 1)
    (heq : X.trace w + B = Rd + E.bind RD.pull) : False := by
  have hRC := S.ratCusp p hp h5
  have hmem : X.pt w ∈ Rd + E.bind RD.pull := by
    rw [← heq]; exact Multiset.mem_add.mpr (Or.inl (pt_mem_trace hX w))
  rcases Multiset.mem_add.mp hmem with h | h
  · exact hX.pt_not_cusp w (hRC.rat_cusp _ (hRd _ h))
  · obtain ⟨y, hy, hxy⟩ := Multiset.mem_bind.mp h
    by_cases hc : (RD.Y p k).IsCusp y
    · exact hX.pt_not_cusp w (hL.pull_cusp hp h5 k y hc _ hxy)
    · have hV := hL.Y_valid hp h5 k
      have hdeg : (RD.Y p k).deg y = 1 := by
        have h1 := le_sum_of_mem' (f := (RD.Y p k).deg) hy
        have h2 := hV.deg_pos y
        omega
      have hrat := GMap.rational_image hV (S.quot.X0_valid hp h5) (hL.toX0_valid hp h5 k) hdeg hc
      exact hmaz (S.mazur p hp hrat)

end Common

/-! ## `prop:53` -/

section P53

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

theorem divDeg_replicate {p : ℕ} (n : ℕ) (y : F.Pt p) :
    F.divDeg (Multiset.replicate n y) = n * F.deg y := by
  simp [F2Model.divDeg, Multiset.map_replicate, Multiset.sum_replicate]

theorem X_divDeg_add {p : ℕ} (D₁ D₂ : Multiset (X.Cl p)) :
    X.divDeg (D₁ + D₂) = X.divDeg D₁ + X.divDeg D₂ := by
  simp [X1Model.divDeg, Multiset.map_add, Multiset.sum_add]

/-- The `lem:relD` case of `prop:53`: `D̄ + B̄ = F + R̄` with `R̄` rational cuspidal of degree `8`
and the rank condition at `F + R̄`; then `D + B = R + π^*y` (`lem:relD`) and `rel_exclusion`. -/
theorem p53_rel (S : StabInputs X F R) {RD : RelData S.Q F} (hL : RelLink RD)
    (relD : RelD RD R S.RC) (hX : X1Link X) {d : ℕ} (w : PointOfOrder d 53)
    (B : Multiset (X.Cl 53)) (hdeg : X.divDeg (X.trace w + B) = 21)
    (Fb Rb : Multiset (F.Pt 53)) (hRb : ∀ c ∈ Rb, F.kind c = FKind.ratCusp)
    (hx : (X.trace w + B).bind R.red = Fb + Rb)
    (hrank : RD.RankCond 53 key53 21 1 (Fb + Rb) Rb) : False := by
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  obtain ⟨Rd, hRd, hRdred⟩ := exists_lift (S.ratCusp 53 hp h5) Rb hRb
  rw [← hRdred] at hrank hx
  obtain ⟨E, hE, heq⟩ := relD relKeys_53 Rd hRd _ hrank _ hdeg hx
  exact rel_exclusion S hL hX hp h5 not_mazur_53 w B Rd hRd E (by rw [hE]) heq

/-- **The field `prop_53`** (`prop:53`): for `9 ≤ d ≤ 21`, `Z ∉ {0, SS₁₃}` at `53`.

Proof (the paper's): `h = ⟨10⟩` of order `13`, `π : X₁(53) → Y = X₁(53)/⟨h⟩`, `t = (h - 1)A₃`;
work in degree `21` with `B = (21 - d)c₀` (`c₀` a rational cusp, here one lifting a point of the
first orbit). If `Z = SS₁₃`, or `Z = 0` and `D̄ + B̄` contains a full orbit of `⟨h⟩` on the rational
cusps, then `D̄ + B̄ = F + R̄` with `R̄` rational cuspidal of degree `8`, and `lem:relD` with the
record `Rec53` gives `D + B = R + π^*y`, excluded by `rel_exclusion` (Mazur at `53`). Otherwise
`Z = 0` and `D̄ + B̄` is a sum of rational cusps of degree `21` with no full orbit: excluded by
`NoOrbitFI53` (`lem:fi` b), proved in `Local6`). -/
theorem prop_53_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    {RD : RelData S.Q F} (hL : RelLink RD) (relD : RelD RD R S.RC)
    {orb : Bool → Multiset (F.Pt 53)} (rec : Rec53 RD orb) (fi : NoOrbitFI53 X F R orb) :
    ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
      (toLocalModel X F R E).Z w ≠ 0 ∧
        ¬ IsOne ((toLocalModel X F R E).SS 53 13) ((toLocalModel X F R E).Z w) := by
  classical
  intro d h9 h21 w
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  have hRC := S.ratCusp 53 hp h5
  have hRa := RedLink.toAt hR 53
  -- the rational cusp `c₀`, lifting a point of the first orbit
  obtain ⟨cb, hcb⟩ : ∃ cb, cb ∈ orb false := Multiset.exists_mem_of_ne_zero (by
    intro h0
    have := rec.orb_deg false
    rw [h0] at this
    simp [F2Model.divDeg] at this)
  obtain ⟨c₀, hc₀, hc₀red⟩ := hRC.lift cb (rec.orb_rat false cb hcb)
  have hcb1 : F.deg cb = 1 := by
    have h1 := hRa.red_deg c₀
    rw [hc₀red, divDeg_one, hRC.rat_deg c₀ hc₀] at h1
    exact h1
  -- `B = (21 - d) c₀`
  set B := Multiset.replicate (21 - d) c₀ with hBdef
  have hBred : B.bind R.red = Multiset.replicate (21 - d) cb := by
    rw [hBdef, bind_replicate, hc₀red, Multiset.nsmul_singleton]
  have hdeg : X.divDeg (X.trace w + B) = 21 := by
    rw [X_divDeg_add, hX.trace_deg w]
    simp only [hBdef, X1Model.divDeg, Multiset.map_replicate, Multiset.sum_replicate,
      hRC.rat_deg c₀ hc₀, smul_eq_mul, mul_one]
    omega
  have hxb : (X.trace w + B).bind R.red =
      R.Zfull w + (R.Cprime w + Multiset.replicate (21 - d) cb) := by
    rw [Multiset.add_bind, hBred]
    change R.Dbar w + _ = _
    rw [R.Dbar_eq, add_assoc]
  have hCB_rat : ∀ c ∈ R.Cprime w + Multiset.replicate (21 - d) cb, F.kind c = FKind.ratCusp := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact (Multiset.mem_filter.mp h).2
    · rw [Multiset.eq_of_mem_replicate h]; exact rec.orb_rat false cb hcb
  have hCdeg := Cprime_deg hX hR w
  have hCBdeg : F.divDeg (R.Cprime w + Multiset.replicate (21 - d) cb) + F.divDeg (R.Zfull w) =
      21 := by
    rw [F2Model.divDeg_add, divDeg_replicate, hcb1]
    omega
  constructor
  · intro hZ
    have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
    set xb := R.Cprime w + Multiset.replicate (21 - d) cb with hxbdef
    rw [h0, zero_add] at hxb
    rw [h0] at hCBdeg
    simp only [F2Model.divDeg, Multiset.map_zero, Multiset.sum_zero, add_zero] at hCBdeg
    by_cases ho : ∃ i, orb i ≤ xb
    · obtain ⟨i, hi⟩ := ho
      have hsplit : xb = orb i + (xb - orb i) := (add_tsub_cancel_of_le hi).symm
      have hRb : ∀ c ∈ xb - orb i, F.kind c = FKind.ratCusp :=
        fun c hc => hCB_rat c (Multiset.mem_of_le tsub_le_self hc)
      have hRbdeg : F.divDeg (xb - orb i) = 8 := by
        have h1 := F2Model.divDeg_add (orb i) (xb - orb i)
        rw [← hsplit, rec.orb_deg i] at h1
        have h2 : F.divDeg xb = 21 := hCBdeg
        omega
      exact p53_rel S hL relD hX w B hdeg (orb i) (xb - orb i) hRb (by rw [hxb, ← hsplit])
        (rec.rank_orb i _ hRb hRbdeg)
    · simp only [not_exists] at ho
      refine fi xb hCB_rat hCBdeg ho w ?_
      rw [R.Dbar_eq, h0, zero_add]
      exact Multiset.le_add_right _ _
  · intro hone
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w hone
    have hk : F.kind y.val = FKind.supersingular := kind_of_toKind_ss hy.1
    have hd : F.deg y.val = 13 := hy.2
    rw [hZ] at hxb hCBdeg
    rw [divDeg_one, hd] at hCBdeg
    exact p53_rel S hL relD hX w B hdeg {y.val} _ hCB_rat hxb
      (rec.rank_ss y.val hk hd _ hCB_rat (by omega))

end P53

/-! ## `(22, 61)` of `prop:cusps` -/

section P61

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- **A4's residual field `cusps61_22`** (`prop:cusps` at `(d, p) = (22, 61)`): `Z ≠ 0`.

Proof: if `Z = 0`, then `D̄ = C'` is a sum of rational cusps of degree `22`; the rank condition with
`r = 0` holds there (`Rec61`, `check_relative_all.log` line 12), so `lem:relD` (`L = {R}`, `R` the
rational lift of `C'`) gives `D = R + π^*E` with `deg E = 0`, excluded by `rel_exclusion`. -/
theorem cusps61_22_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    {RD : RelData S.Q F} (hL : RelLink RD) (relD : RelD RD R S.RC) (rec : Rec61 RD) :
    ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0 := by
  intro w hZ
  have hp : (61 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 61 := by norm_num
  have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
  have hD : R.Dbar w = R.Cprime w := by rw [R.Dbar_eq, h0, zero_add]
  have hrat : ∀ c ∈ R.Dbar w, F.kind c = FKind.ratCusp := by
    rw [hD]; exact fun c hc => (Multiset.mem_filter.mp hc).2
  have hdeg : F.divDeg (R.Dbar w) = 22 := RedModel.divDeg_Dbar hX hR w
  obtain ⟨Rd, hRd, hRdred⟩ := exists_lift (S.ratCusp 61 hp h5) (R.Dbar w) hrat
  have hrank := rec (R.Dbar w) hrat hdeg
  rw [← hRdred] at hrank
  obtain ⟨E', hE, heq⟩ := relD relKeys_61 Rd hRd _ hrank (X.trace w) (hX.trace_deg w)
    (by rw [hRdred]; rfl)
  exact rel_exclusion S hL hX hp h5 not_mazur_61 w 0 Rd hRd E' (by rw [hE]; omega)
    (by rw [add_zero]; exact heq)

end P61

/-! ## `lem:Y73`, `lem:Y89` and the last step of `prop:nonordinary` -/

section PNonord

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (O) **`lem:Y73`** and **`lem:Y89`** on a quotient model `Q2` (C's `X1Quot`, with `H = ⟨2⟩`
at every prime: `Q2.gH p = 2`): every non-cuspidal closed point of `Y = X₁(p)/⟨2⟩` has degree at
least `3`, for `p = 73` (`⟨2⟩` of order `9`) and `p = 89` (order `11`). Statements about the fixed
curves `Y` alone (no witnesses, no reduction). The paper's proofs use `lem:finite`,
`prop:gonality` a), `lem:stabgen` at `ℓ = 3`, `lem:CM`, Mazur, the traces of `gonality/verify_medium.py`
(`lem:Y73`), and `[NajmanVukorepa, Section 9.4]` with the Weil pairing (`lem:Y89`). -/
structure LemY {X : X1Model} {G : X1Geom X} (Q2 : X1Quot G) : Prop where
  Y73 : ∀ y : (Q2.XH 73).Cl, ¬ (Q2.XH 73).IsCusp y → 3 ≤ (Q2.XH 73).deg y
  Y89 : ∀ y : (Q2.XH 89).Cl, ¬ (Q2.XH 89).IsCusp y → 3 ≤ (Q2.XH 89).deg y

/-- The pairs of the last step of `prop:nonordinary` (`gonality/verify_medium.py`): the prime, the
order of `⟨2⟩` and the bound `3 · 22 < p - 1`. -/
theorem nonordY_facts : ∀ dp ∈ ([(9, 73), (18, 73), (22, 89)] : List (ℕ × ℕ)),
    dp.2.Prime ∧ dp.2 < 10 ^ 5 ∧ (strangeRaw.lookup dp.2).getD [] = [] ∧
      ordDelta dp.2 2 * 2 ≥ dp.1 ∧ ordDelta dp.2 2 ∣ dp.1 ∧ 3 * dp.1 < dp.2 - 1 ∧
        dp.1 * dp.1 * 4 ≤ 120 * dp.2 ^ 2 := by
  decide

/-- **The field `nonordinary_Y`** (the last step of the proof of `prop:nonordinary`): for
`(d, p) ∈ {(9, 73), (18, 73), (22, 89)}` the support of `Z` contains an ordinary point.

Proof (the paper's): otherwise `⟨2⟩Z = Z` (`lem:frob2`), so `⟨2⟩D = D` (`lem:stab`, with
`lem:finite` and `prop:gonality` a)); `⟨2⟩` acts freely on the `n = [ℚ(x):ℚ] ≤ d < (p-1)/3`
geometric points of the closed point `x` of the witness (`lem:CM`), so its image `π(x)` on
`Y = X₁(p)/⟨2⟩` has degree `n / ord⟨2⟩ ≤ d / ord⟨2⟩ ≤ 2` (`lem:orbits`, C's `deg_piH_mul`), and it
is not a cusp; this contradicts `lem:Y73`, `lem:Y89`. -/
theorem nonordinary_Y_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    {Q2 : X1Quot S.G} (hQ2 : X1QuotLink Q2) (gH2 : ∀ p, Q2.gH p = 2) (lemY : LemY Q2) :
    ∀ {d p : ℕ}, (d = 9 ∧ p = 73 ∨ d = 18 ∧ p = 73 ∨ d = 22 ∧ p = 89) →
      ∀ w : PointOfOrder d p, (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w) := by
  intro d p hdp w
  by_contra hno
  have hmem : (d, p) ∈ ([(9, 73), (18, 73), (22, 89)] : List (ℕ × ℕ)) := by
    rcases hdp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨hp, hlt, hnone, hord2, -, h3, -⟩ := nonordY_facts (d, p) hmem
  dsimp only at hp hlt hnone hord2 h3
  have hp73 : 73 ≤ p := by rcases hdp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hd22 : d ≤ 22 := by rcases hdp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have h5 : 5 ≤ p := by omega
  have h2 : ¬ p ∣ 2 := not_dvd_of_lt (by norm_num) (by omega)
  -- `⟨2⟩ Z = Z` (`lem:frob2`)
  have hZ : (R.Zfull w).map (F.dia 2) = R.Zfull w := by
    apply map_eq_of_fix
    intro y hy
    apply S.frob2 hp h5
    have hnr := RedModel.Zfull_not_ratCusp w y hy
    have hmem' : y ∈ (R.Zsub w).map Subtype.val := by rw [R.Zsub_val]; exact hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hmem'
    have hno' : toKind (F.kind x.val) ≠ Kind.ordinary := fun h => hno ⟨x, hx, h⟩
    rcases h' : F.kind x.val with _ | _ | _ | _
    · exact absurd (by rw [h']; rfl) hno'
    · exact Or.inl rfl
    · exact absurd h' hnr
    · exact Or.inr rfl
  have hgon : d + F.divDeg (R.Cprime w) < S.gon p := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound p hp h5
    have h3 : 73 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp73 2
    omega
  have hfin := S.diamondFinite_not_strange hp h5 hlt hnone h2
  -- `⟨2⟩ D = D` (`lem:stab`), so `⟨2⟩ x = x`
  obtain ⟨hD, -⟩ := stab S.pic S.picDia S.geom hX (RedLink.toAt hR p) (S.ratCusp p hp h5)
    (S.redPic p hp h5) S.closed hp h5 h2 hfin w hZ hgon
  have hfix := fix_pt_of_trace hX w hD
  have hn : X.deg (X.pt w) ≤ d := Nat.le_of_dvd (by omega) (hX.pt_deg_dvd w)
  have hnc := hX.pt_not_cusp w
  -- the image on `Y = X₁(p)/⟨2⟩`
  have hmul := deg_piH_mul S.geom hQ2 hp h5 (by rw [gH2]; exact h2) hnc
    (by rw [gH2]; exact hfix) (by omega)
  rw [gH2] at hmul
  have hyc : ¬ (Q2.XH p).IsCusp (Q2.piH p (X.pt w)) :=
    fun hc => hnc ((hQ2.piH_valid hp h5).cusp_of _ hc)
  have hy3 : 3 ≤ (Q2.XH p).deg (Q2.piH p (X.pt w)) := by
    rcases hdp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact lemY.Y73 _ hyc
    · exact lemY.Y73 _ hyc
    · exact lemY.Y89 _ hyc
  have hpos : 0 < ordDelta p 2 := by omega
  have : 3 * ordDelta p 2 ≤ X.deg (X.pt w) := by
    rw [← hmul]; exact Nat.mul_le_mul_right _ hy3
  omega

end PNonord

/-! ## Degenerate models

* `RankCond := True`: `lem:relD` (`RelD`) is refuted as soon as there is a rational cusp at a prime
  of `relKeys` (`relD_true_refuted`: take `D = c`, `R = 2c`), so the records (F) and `lem:relD`
  (E/O) are coupled only through the abstract predicate `RankCond`, whose meaning is fixed by its
  docstring (the same trust point as A4's `FormalImm`).
* `RankCond := False`: the records fail as soon as one rational cuspidal divisor of the right degree
  exists (`rec61_false`; `Rec53.rank_orb` likewise).
* `Y` without non-cuspidal closed points: `LemY` holds trivially (`lemY_vacuous`), but C's
  `X1QuotLink` maps the closed point of a witness to a non-cuspidal closed point of `Y`
  (`piH_pt_noncusp`), so such a model has no witnesses at `73`, `89`: the content of
  `nonordinary_Y` rests on `LemY` (O) together with the (M) link `X1QuotLink Q2`, `gH2` (that `Y` is
  the real quotient by `⟨2⟩`).
* Reduction onto the rational cusps (`Z ≡ 0`): then `prop_53` (its first half), `cusps61_22` are
  "no witness"; `prop_53_of`, `cusps61_22_of` derive exactly that from `lem:relD`, `lem:fi` b) and
  the records, so these inputs are not satisfiable by such a reduction if witnesses exist.
-/

section Degenerate

variable {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}

theorem relD_true_refuted (RD : RelData Q F) (R : RedModel X F) (RC : RatCusps X)
    (htrue : ∀ p k d r x y, RD.RankCond p k d r x y) {p k : ℕ} (hk : (p, k) ∈ relKeys)
    {c : X.Cl p} (hc : RC.IsRat c) (hdeg : X.deg c = 1) : ¬ RelD RD R RC := by
  intro relD
  obtain ⟨E, -, heq⟩ := relD (d := 1) (r := 0) hk ({c, c} : Multiset (X.Cl p))
    (by simp [hc]) _ (htrue _ _ _ _ _ _) ({c} : Multiset (X.Cl p))
    (by simp [X1Model.divDeg, hdeg]) rfl
  have h := congrArg Multiset.card heq
  simp only [Multiset.card_singleton, Multiset.card_add, Multiset.insert_eq_cons,
    Multiset.card_cons] at h
  omega

theorem rec61_false (RD : RelData Q F) (hfalse : ∀ p k d r x y, ¬ RD.RankCond p k d r x y)
    (xbar : Multiset (F.Pt 61)) (hrat : ∀ c ∈ xbar, F.kind c = FKind.ratCusp)
    (hdeg : F.divDeg xbar = 22) : ¬ Rec61 RD :=
  fun rec => hfalse _ _ _ _ _ _ (rec xbar hrat hdeg)

theorem lemY_vacuous (Q2 : X1Quot G) (h73 : ∀ y, (Q2.XH 73).IsCusp y)
    (h89 : ∀ y, (Q2.XH 89).IsCusp y) : LemY Q2 :=
  ⟨fun y hy => absurd (h73 y) hy, fun y hy => absurd (h89 y) hy⟩

theorem piH_pt_noncusp (hX : X1Link X) {Q2 : X1Quot G} (hQ2 : X1QuotLink Q2) {d p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (w : PointOfOrder d p) :
    ¬ (Q2.XH p).IsCusp (Q2.piH p (X.pt w)) :=
  fun hc => hX.pt_not_cusp w ((hQ2.piH_valid hp h5).cusp_of _ hc)

end Degenerate

/-! ## `RelInputs` -/

/-- The inputs of track A5 over the shared models `X`, `F`, `R` and A2's `StabInputs S` (whose
geometric points `S.G`, quotients `S.Q`, Mazur `S.mazur`, rational cusps `S.RC` are used).
Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison,
(F) finite computational evidence. -/
structure RelInputs (X : X1Model) (F : F2Model) (R : RedModel X F) (S : StabInputs X F R) :
    Type 1 where
  /-- Abstract data: the quotients `Y = X₁(p)/H'` at the keys of `relKeys`, `π^*`, `Y → X₀(p)`,
  the rank condition. -/
  RD : RelData S.Q F
  /-- (M) `Y` and `Y → X₀(p)` valid, `π^*` of a cusp supported on cusps. -/
  link : RelLink RD
  /-- (E/O) `lem:relD` (with `lem:relative`), rational form, at the keys of `relKeys` (premises
  (E) folded in, see `RelD`). -/
  relD : RelD RD R S.RC
  /-- Abstract data: the two orbits of `⟨10⟩` on the `𝔽₂`-rational cusps of `X₁(53)_{𝔽₂}`. -/
  orb53 : Bool → Multiset (F.Pt 53)
  /-- (F) the records at `53` (`degree21/verify53_q3.log` lines 2–3). -/
  rec53 : Rec53 RD orb53
  /-- (F) the record at `(22, 61)` (`degree22/check_relative_all.log` line 12). -/
  rec61 : Rec61 RD
  /-- Abstract data: C's quotient model with `H = ⟨2⟩` (`Y = X₁(p)/⟨2⟩`). -/
  Q2 : X1Quot S.G
  /-- (M) C's `X1QuotLink` for `Q2`. -/
  quot2 : X1QuotLink Q2
  /-- (M, definition) `H = ⟨2⟩` at every prime. -/
  gH2 : ∀ p, Q2.gH p = 2
  /-- (O) `lem:Y73` and `lem:Y89` on `Q2`. -/
  lemY : LemY Q2

namespace RelInputs

variable {X : X1Model} {F : F2Model} {R : RedModel X F} {S : StabInputs X F R}

/-- `prop_53` from `RelInputs` and the `lem:fi` b) case `NoOrbitFI53` (proved in `Local6`). -/
theorem prop53 (I : RelInputs X F R S) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (fi : NoOrbitFI53 X F R I.orb53) :
    ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
      (toLocalModel X F R E).Z w ≠ 0 ∧
        ¬ IsOne ((toLocalModel X F R E).SS 53 13) ((toLocalModel X F R E).Z w) :=
  prop_53_of S E hX hR I.link I.relD I.rec53 fi

/-- `cusps61_22` from `RelInputs`. -/
theorem cusps61_22 (I : RelInputs X F R S) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) :
    ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0 :=
  cusps61_22_of S E hX hR I.link I.relD I.rec61

/-- `nonordinary_Y` from `RelInputs`. -/
theorem nonordinaryY (I : RelInputs X F R S) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) :
    ∀ {d p : ℕ}, (d = 9 ∧ p = 73 ∨ d = 18 ∧ p = 73 ∨ d = 22 ∧ p = 89) →
      ∀ w : PointOfOrder d p, (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w) :=
  nonordinary_Y_of S E hX hR I.quot2 I.gH2 I.lemY

end RelInputs

end Paper57.Stage2.Rel
