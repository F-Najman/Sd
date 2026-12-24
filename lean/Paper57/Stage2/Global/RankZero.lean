import Paper57.Stage2.Global.Geom
import Mathlib.GroupTheory.OrderOfElement

/-!
# Paper 57, Stage 2 (track C): divisor classes and the first sentence of `prop:rankzero`

Manuscript `Overleaf manuscript` (c179ab2), `sections/04_global.tex`, `prop:rankzero`; it uses
`lem:finite` (finiteness of `J₁(p)(ℚ)` for `p ∈ {41, 47, 59, 71}`), `lem:torsion` b), c),
`lem:closed` and `[DSt, Proposition 2.2]`.

## The model

Effective divisors over `ℚ` on `X₁(p)` are multisets of closed points (as in the shared interface,
where the trace divisor `X1Model.trace` is such a multiset). `X1Pic X` adds:

* `Pic p`: the Picard group of `X₁(p)` over `ℚ` (divisors over `ℚ` modulo principal divisors of
  functions over `ℚ`), an abelian group, with the class `cls x` of a closed point, the degree
  `pdeg`, and `J p = ker pdeg`, which is `J₁(p)(ℚ)` (as `X₁(p)` has a rational point);
* `T2 x`: the Hecke correspondence `T₂` applied to a closed point, an effective divisor over `ℚ`;
* `T2P p`, `diaP p a`: `T₂` and `⟨a⟩` on `Pic p`;
* `c0 p`: a rational cusp.

`X1PicLink` collects the (M) and (E) facts relating these objects. The divisor class of an
effective divisor is `divCls D = ∑ cls x`, and `A₂ = T₂ - 1 - 2⟨2⟩` on `Pic p` is `X1Pic.A2`.

## Results

* `not_mem_S_of_J_finite`: the first sentence of `prop:rankzero`, uniformly: if `J₁(p)(ℚ)` is
  finite, `A₂` kills its torsion, and `3d < gon`, then `p ∉ S(d)`; the proof is the paper's.
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2

/-- Divisor classes on the curves `X₁(p)` over `ℚ`, with `T₂`, the diamond operators and a
rational cusp. -/
structure X1Pic (X : X1Model) : Type 1 where
  /-- the Picard group of `X₁(p)` over `ℚ` -/
  Pic : ℕ → Type
  [grp : ∀ p, AddCommGroup (Pic p)]
  /-- the class of a closed point (as a divisor over `ℚ`) -/
  cls : {p : ℕ} → X.Cl p → Pic p
  /-- the degree of a divisor class -/
  pdeg : (p : ℕ) → Pic p →+ ℤ
  /-- `T₂ x` for a closed point `x`: the effective divisor `∑_C (E/C, P mod C)` over `ℚ` -/
  T2 : {p : ℕ} → X.Cl p → Multiset (X.Cl p)
  /-- `T₂` on `Pic p` -/
  T2P : (p : ℕ) → Pic p →+ Pic p
  /-- `⟨a⟩` on `Pic p` -/
  diaP : (p : ℕ) → ℕ → Pic p →+ Pic p
  /-- a rational cusp `c₀` of `X₁(p)` -/
  c0 : (p : ℕ) → X.Cl p

attribute [instance] X1Pic.grp

namespace X1Pic

variable {X : X1Model} (P : X1Pic X)

/-- The class of an effective divisor. -/
def divCls {p : ℕ} (D : Multiset (X.Cl p)) : P.Pic p := (D.map P.cls).sum

/-- `T₂` on effective divisors. -/
def T2D {p : ℕ} (D : Multiset (X.Cl p)) : Multiset (X.Cl p) := D.bind P.T2

/-- `A₂ = T₂ - 1 - 2⟨2⟩` on `Pic p`. -/
def A2 (p : ℕ) (c : P.Pic p) : P.Pic p := P.T2P p c - c - 2 • P.diaP p 2 c

/-- `J₁(p)(ℚ)`: the classes of degree `0`. -/
def J (p : ℕ) : Set (P.Pic p) := {c | P.pdeg p c = 0}

/-- `(⟨a⟩ - 1) J₁(p)(ℚ)` is finite. -/
def DiamondFinite (p a : ℕ) : Prop := ((fun c => P.diaP p a c - c) '' P.J p).Finite

/-- `A₂` kills `J₁(p)(ℚ)_tors`. -/
def A2KillsTors (p : ℕ) : Prop := ∀ c ∈ P.J p, IsOfFinAddOrder c → P.A2 p c = 0

theorem divCls_zero {p : ℕ} : P.divCls (0 : Multiset (X.Cl p)) = 0 := by simp [divCls]

theorem divCls_cons {p : ℕ} (x : X.Cl p) (D : Multiset (X.Cl p)) :
    P.divCls (x ::ₘ D) = P.cls x + P.divCls D := by simp [divCls]

theorem divCls_add {p : ℕ} (D D' : Multiset (X.Cl p)) :
    P.divCls (D + D') = P.divCls D + P.divCls D' := by simp [divCls]

theorem divCls_nsmul {p : ℕ} (n : ℕ) (D : Multiset (X.Cl p)) :
    P.divCls (n • D) = n • P.divCls D := by simp [divCls, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem divCls_replicate {p : ℕ} (n : ℕ) (x : X.Cl p) :
    P.divCls (Multiset.replicate n x) = n • P.cls x := by simp [divCls]

end X1Pic

theorem divDeg_add {X : X1Model} {p : ℕ} (D D' : Multiset (X.Cl p)) :
    X.divDeg (D + D') = X.divDeg D + X.divDeg D' := by simp [X1Model.divDeg]

theorem divDeg_nsmul {X : X1Model} {p : ℕ} (n : ℕ) (D : Multiset (X.Cl p)) :
    X.divDeg (n • D) = n * X.divDeg D := by
  simp [X1Model.divDeg, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem divDeg_cons {X : X1Model} {p : ℕ} (x : X.Cl p) (D : Multiset (X.Cl p)) :
    X.divDeg (x ::ₘ D) = X.deg x + X.divDeg D := by simp [X1Model.divDeg]

/-- The facts about divisor classes, `T₂`, `⟨a⟩` and `c₀` used in `prop:rankzero`, for primes
`p ≥ 5`, with categories. -/
structure X1PicLink {X : X1Model} (P : X1Pic X) : Prop where
  /-- (M) the class of a closed point has its degree -/
  pdeg_cls : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : X.Cl p, P.pdeg p (P.cls x) = X.deg x
  /-- (M) `T₂` is a correspondence of degree `3 = 2 + 1` -/
  T2_deg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : X.Cl p, X.divDeg (P.T2 x) = 3 * X.deg x
  /-- (M) `T₂` on `Pic p` is induced by `T₂` on divisors -/
  T2_cls : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : X.Cl p, P.divCls (P.T2 x) = P.T2P p (P.cls x)
  /-- (M) `⟨a⟩` on `Pic p` is induced by `⟨a⟩` on closed points (only `a = 2` is used below;
  the general form fixes the meaning of `DiamondFinite`) -/
  dia_cls : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (x : X.Cl p), ¬ p ∣ a →
    P.diaP p a (P.cls x) = P.cls (X.dia a x)
  /-- (M) `⟨a⟩` preserves degrees -/
  dia_deg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (x : X.Cl p), ¬ p ∣ a →
    X.deg (X.dia a x) = X.deg x
  /-- (M) `c₀` is a rational point -/
  c0_deg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → X.deg (P.c0 p) = 1
  /-- (E) `lem:torsion` c) for `q = 2` at the rational cusp `c₀`: `T₂ c₀ = c₀ + 2⟨2⟩c₀` as
  divisors (`[DKSS, remark after Proposition 2.4]`, `[parent, Sections 1.5 and 2.4]`, transported by
  the Atkin–Lehner involution as in the proof of `lem:torsion`) -/
  T2_c0 : ∀ {p : ℕ}, p.Prime → 5 ≤ p →
    P.T2 (P.c0 p) = P.c0 p ::ₘ Multiset.replicate 2 (X.dia 2 (P.c0 p))

namespace X1PicLink

variable {X : X1Model} {P : X1Pic X} (hP : X1PicLink P)
include hP

theorem pdeg_divCls {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (D : Multiset (X.Cl p)) :
    P.pdeg p (P.divCls D) = (X.divDeg D : ℤ) := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Pic.divCls, X1Model.divDeg]
  | cons x D ih =>
    rw [P.divCls_cons, map_add, ih, hP.pdeg_cls hp h5 x, divDeg_cons, Nat.cast_add]

theorem divCls_T2D {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (D : Multiset (X.Cl p)) :
    P.divCls (P.T2D D) = P.T2P p (P.divCls D) := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Pic.divCls, X1Pic.T2D]
  | cons x D ih =>
    rw [X1Pic.T2D, Multiset.cons_bind, P.divCls_add, ← X1Pic.T2D, ih, hP.T2_cls hp h5 x,
      P.divCls_cons, map_add]

theorem divDeg_T2D {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (D : Multiset (X.Cl p)) :
    X.divDeg (P.T2D D) = 3 * X.divDeg D := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Model.divDeg, X1Pic.T2D]
  | cons x D ih =>
    rw [X1Pic.T2D, Multiset.cons_bind, divDeg_add, ← X1Pic.T2D, ih, hP.T2_deg hp h5 x,
      divDeg_cons]
    ring

theorem divCls_map_dia {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (D : Multiset (X.Cl p)) : P.divCls (D.map (X.dia a)) = P.diaP p a (P.divCls D) := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Pic.divCls]
  | cons x D ih =>
    rw [Multiset.map_cons, P.divCls_cons, ih, P.divCls_cons, map_add, hP.dia_cls hp h5 a x ha]

theorem divDeg_map_dia {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (D : Multiset (X.Cl p)) : X.divDeg (D.map (X.dia a)) = X.divDeg D := by
  induction D using Multiset.induction_on with
  | empty => simp [X1Model.divDeg]
  | cons x D ih =>
    rw [Multiset.map_cons, divDeg_cons, ih, divDeg_cons, hP.dia_deg hp h5 a x ha]

/-- `A₂ c₀ = 0` in `Pic p`. -/
theorem A2_c0 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : P.A2 p (P.cls (P.c0 p)) = 0 := by
  have h2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega
  rw [X1Pic.A2, ← hP.T2_cls hp h5, hP.T2_c0 hp h5, P.divCls_cons, P.divCls_replicate,
    hP.dia_cls hp h5 2 _ h2]
  abel

end X1PicLink

/-- (E) `[DSt, Proposition 2.2]` with `h₁ = x`, `h₂ = 1 + 2⟨2⟩` and `q = 2` (so `t = A₂`), for
divisors over `ℚ` (their base change to `ℂ` is compatible with `T₂`, `⟨2⟩` and the cusps, (M)):
if `A₂ (D₁ - D₂) = 0` as a divisor, i.e. `T₂D₁ + D₂ + 2⟨2⟩D₂ = T₂D₂ + D₁ + 2⟨2⟩D₁`, then
`D₁ - D₂` is supported on the cusps, i.e. `D₁ + C₂ = D₂ + C₁` for effective cuspidal divisors
`C₁`, `C₂`. -/
def DSt22 {X : X1Model} (P : X1Pic X) : Prop :=
  ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
    P.T2D D₁ + D₂ + 2 • D₂.map (X.dia 2) = P.T2D D₂ + D₁ + 2 • D₁.map (X.dia 2) →
      ∃ C₁ C₂ : Multiset (X.Cl p), (∀ x ∈ C₁, X.IsCusp x) ∧ (∀ x ∈ C₂, X.IsCusp x) ∧
        D₁ + C₂ = D₂ + C₁

/-- An element of a finite subset of `Pic p` that contains all its multiples is torsion; here:
classes of degree `0` when `J₁(p)(ℚ)` is finite. -/
theorem isOfFinAddOrder_of_J_finite {X : X1Model} (P : X1Pic X) {p : ℕ} (hfin : (P.J p).Finite)
    {c : P.Pic p} (hc : c ∈ P.J p) : IsOfFinAddOrder c := by
  rw [← finite_multiples]
  refine hfin.subset ?_
  intro z hz
  obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
  change P.pdeg p (n • c) = 0
  rw [map_nsmul, show P.pdeg p c = 0 from hc, smul_zero]

/-- An element `(⟨a⟩ - 1) c` with `c ∈ J₁(p)(ℚ)` is torsion when `(⟨a⟩ - 1) J₁(p)(ℚ)` is finite (its
multiples `(⟨a⟩ - 1)(n c)` lie in that set). -/
theorem isOfFinAddOrder_of_J_finite_image {X : X1Model} {P : X1Pic X} {p a : ℕ}
    (hfin : P.DiamondFinite p a) {e : P.Pic p}
    (h : ∀ n : ℕ, ∃ c ∈ P.J p, P.diaP p a c - c = n • e) : IsOfFinAddOrder e := by
  rw [← finite_multiples]
  refine hfin.subset ?_
  intro z hz
  obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
  exact h n

/-- The first sentence of `prop:rankzero`, for any prime `p ≥ 5` with `J₁(p)(ℚ)` finite: if `A₂`
kills `J₁(p)(ℚ)_tors` and `3d < gon_ℚ X₁(p)`, then `p ∉ S(d)`.

Proof (the paper's): let `D` be the trace divisor of a point of order `p` over a field of degree
`d`. The class `[D - d c₀]` lies in the finite group `J₁(p)(ℚ)`, so it is torsion and killed by
`A₂`; as `A₂ c₀ = 0`, `T₂ D ∼ D + 2⟨2⟩D`. Both are effective of degree `3d < gon`, so they are
equal (`lem:closed`), and by `[DSt, Proposition 2.2]` `D` is supported on cusps, which is false.

Hypotheses beyond the model links: `closed` (E, `lem:closed`, for the given `gon`), `dst22`
(E, `[DSt, Proposition 2.2]` with `h₁ = x`, `h₂ = 1 + 2⟨2⟩`, `q = 2`, for divisors over `ℚ`),
`hfin` (E, `lem:finite`), `htor` (E, `lem:torsion` b)). -/
theorem not_mem_S_of_J_finite {X : X1Model} (hX : X1Link X) {P : X1Pic X} (hP : X1PicLink P)
    {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (dst22 : DSt22 P)
    {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hfin : (P.J p).Finite) (htor : P.A2KillsTors p)
    (hgon : 3 * d < gon p) : p ∉ S d := by
  rintro ⟨-, ⟨w⟩⟩
  have h2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega
  set D := X.trace w with hD
  have hdeg : X.divDeg D = d := hX.trace_deg w
  set E : P.Pic p := P.divCls D - (d : ℤ) • P.cls (P.c0 p) with hEdef
  have hE : E ∈ P.J p := by
    change P.pdeg p E = 0
    rw [hEdef, map_sub, map_zsmul, hP.pdeg_divCls hp h5, hP.pdeg_cls hp h5, hP.c0_deg hp h5, hdeg]
    simp
  have hA := htor E hE (isOfFinAddOrder_of_J_finite P hfin hE)
  have hAD : P.A2 p (P.divCls D) = 0 := by
    have hc0 := hP.A2_c0 hp h5
    have hsplit : P.divCls D = E + (d : ℤ) • P.cls (P.c0 p) := by rw [hEdef]; abel
    simp only [X1Pic.A2] at hA hc0 ⊢
    rw [hsplit, map_add, map_add, map_zsmul, map_zsmul]
    calc P.T2P p E + (d : ℤ) • P.T2P p (P.cls (P.c0 p)) - (E + (d : ℤ) • P.cls (P.c0 p)) -
          2 • (P.diaP p 2 E + (d : ℤ) • P.diaP p 2 (P.cls (P.c0 p)))
        = (P.T2P p E - E - 2 • P.diaP p 2 E) + (d : ℤ) • (P.T2P p (P.cls (P.c0 p)) -
            P.cls (P.c0 p) - 2 • P.diaP p 2 (P.cls (P.c0 p))) := by
          rw [smul_sub, smul_sub, smul_comm (d : ℤ) (2 : ℕ)]; abel
      _ = 0 := by rw [hA, hc0, smul_zero, add_zero]
  -- `T₂ D` and `D + 2⟨2⟩D` are linearly equivalent
  have hcls : P.divCls (P.T2D D) = P.divCls (D + 2 • D.map (X.dia 2)) := by
    rw [hP.divCls_T2D hp h5, P.divCls_add, P.divCls_nsmul, hP.divCls_map_dia hp h5 h2]
    simp only [X1Pic.A2] at hAD
    rw [sub_sub, sub_eq_zero] at hAD
    exact hAD
  have hdeg3 : X.divDeg (P.T2D D) = X.divDeg (D + 2 • D.map (X.dia 2)) := by
    rw [hP.divDeg_T2D hp h5, divDeg_add, divDeg_nsmul, hP.divDeg_map_dia hp h5 h2]
    ring
  have heq := closed hp h5 _ _ hdeg3 hcls (by rw [hP.divDeg_T2D hp h5, hdeg]; exact hgon)
  obtain ⟨C₁, C₂, hC₁, -, hC⟩ := dst22 hp h5 D 0 (by rw [heq]; simp [X1Pic.T2D])
  have hcusp : ∀ x ∈ D, X.IsCusp x := fun x hx =>
    hC₁ x (by rw [zero_add] at hC; rw [← hC]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hmem : X.pt w ∈ D := by
    rw [hD, X1Model.trace, Multiset.mem_replicate]
    refine ⟨?_, rfl⟩
    have h1 := hX.pt_deg_dvd w
    have h2 := hX.deg_pos (X.pt w)
    have hdpos : 0 < d := by
      -- `K` is a field of degree `d`
      have hpos : 0 < Module.finrank ℚ w.K := Module.finrank_pos
      rwa [w.finrank_eq] at hpos
    exact (Nat.div_pos (Nat.le_of_dvd hdpos h1) h2).ne'
  exact hX.pt_not_cusp w (hcusp _ hmem)

end Paper57.Stage2.Global
