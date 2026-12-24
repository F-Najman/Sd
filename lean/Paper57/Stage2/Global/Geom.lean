import Paper57.Stage2.Interface
import Paper57.Stage2.Global.Delta
import Paper57.Stage2.Global.FreeOrbit

/-!
# Paper 57, Stage 2 (track C): geometric points, the diamond action and `lem:orbits`

Manuscript `Overleaf manuscript` (c179ab2), `sections/02_notation.tex`: `lem:silverberg`, `lem:CM`,
`lem:orbits`, and the single-orbit step of the proof of `prop:medium` (`sections/04_global.tex`).

## The model

* `GCurve Γ`: a curve over `ℚ` seen through its closed points `Cl` (with degree `deg` and the
  cusps `IsCusp`) and its geometric points `Pt` (the points over `ℚ̄`), with the map `cl` sending a
  geometric point to the closed point below it and an action `gal` of a group `Γ` (intended:
  `Gal(ℚ̄/ℚ)`; no group axiom is used, so none is assumed). `GCurve.Valid` (M) says that the closed
  points are the Galois orbits: the fibre of `x` has exactly `deg x ≥ 1` elements, `Γ` preserves the
  fibres and acts transitively on each of them.
* `GMap C D`: a morphism over `ℚ` on closed and geometric points; `GMap.Valid` (M): compatible
  with `cl`, Galois equivariant on geometric points, and the preimage of a cusp is a cusp.
* `X1Geom X`: the geometric points of the curves `X₁(p)` of an `X1Model` (the shared interface
  `Paper57/Stage2/Interface.lean`), the diamond operators `gdia a` on them, and two pieces of
  data used in `lem:CM`: `autOrd y = #𝒪^×` and `CMIn y` (the elliptic curve of `y` has CM by an
  order `𝒪` whose fraction field lies in `ℚ(x)`, `x = cl y`).
* `X1GeomLink G` (M, E): the facts about these objects used below, with categories.
* `X1Quot G`: the curves `X₀(p)` and `X_H` with the maps `X₁(p) → X₀(p)`, `X₁(p) → X_H` and
  `X_H → X₀(p)`; `X1QuotLink` (M).

## Results (all proved here)

* `X1GeomLink.cm_bound`: the inequality of `lem:CM`, from Silverberg (E) and the automorphism
  step (M).
* `orbits`: `lem:orbits` b) for `H = ⟨a⟩`: a non-cuspidal closed point of degree `d` fixed by
  `⟨a⟩`, with `3d < p - 1`, has `ord(a) ∣ d`, because `⟨a⟩` acts freely on its `d` geometric
  points.
* `single_orbit`: if moreover `ord(a) = d`, its geometric points form one orbit of `⟨a⟩`, so its
  image on `X₀(p)` is a non-cuspidal rational point.
* `image_deg_one`: if the image of a non-cuspidal closed point on `X_H` has degree `1`, then
  `X₀(p)` has a non-cuspidal rational point.
* `S_sub_Snew`: `p ∈ S(d)` gives a non-cuspidal closed point of degree `d' ∣ d` (from `X1Link`).
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2

/-! ## Curves through closed and geometric points -/

/-- A curve over `ℚ` through its closed points and its geometric points with a Galois action. -/
structure GCurve (Γ : Type) : Type 1 where
  /-- closed points -/
  Cl : Type
  /-- the degree `[ℚ(x) : ℚ]` -/
  deg : Cl → ℕ
  /-- cusps -/
  IsCusp : Cl → Prop
  /-- geometric points -/
  Pt : Type
  /-- the closed point below a geometric point -/
  cl : Pt → Cl
  /-- the Galois action on geometric points -/
  gal : Γ → Pt → Pt

namespace GCurve

variable {Γ : Type} (C : GCurve Γ)

/-- The geometric points of a closed point. -/
def fibre (x : C.Cl) : Set C.Pt := {y | C.cl y = x}

@[simp] theorem mem_fibre {x : C.Cl} {y : C.Pt} : y ∈ C.fibre x ↔ C.cl y = x := Iff.rfl

/-- `C` has a non-cuspidal rational point (a closed point of degree `1`). -/
def HasNoncuspRational : Prop := ∃ z : C.Cl, C.deg z = 1 ∧ ¬ C.IsCusp z

/-- (M) The closed points are the Galois orbits of geometric points. -/
structure Valid : Prop where
  /-- closed points have positive degree -/
  deg_pos : ∀ x, 0 < C.deg x
  /-- a closed point of degree `n` has exactly `n` geometric points -/
  ncard_fibre : ∀ x, (C.fibre x).ncard = C.deg x
  /-- Galois preserves the closed point below a geometric point -/
  cl_gal : ∀ σ y, C.cl (C.gal σ y) = C.cl y
  /-- Galois acts transitively on the geometric points of a closed point -/
  trans : ∀ y y', C.cl y = C.cl y' → ∃ σ, C.gal σ y = y'

variable {C}

theorem Valid.finite_fibre (h : C.Valid) (x : C.Cl) : (C.fibre x).Finite :=
  Set.finite_of_ncard_pos (by rw [h.ncard_fibre]; exact h.deg_pos x)

theorem Valid.nonempty_fibre (h : C.Valid) (x : C.Cl) : (C.fibre x).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [h.ncard_fibre]; exact (h.deg_pos x).ne')

end GCurve

/-- A morphism of curves over `ℚ`, on closed points and on geometric points. -/
structure GMap {Γ : Type} (C D : GCurve Γ) : Type where
  /-- on closed points -/
  f : C.Cl → D.Cl
  /-- on geometric points -/
  fg : C.Pt → D.Pt

namespace GMap

variable {Γ : Type} {C D : GCurve Γ} (m : GMap C D)

/-- (M) The map is defined over `ℚ`, compatible on closed and geometric points, and cusps
pull back to cusps. -/
structure Valid : Prop where
  cl_fg : ∀ y, D.cl (m.fg y) = m.f (C.cl y)
  gal_fg : ∀ σ y, m.fg (C.gal σ y) = D.gal σ (m.fg y)
  cusp_of : ∀ x, D.IsCusp (m.f x) → C.IsCusp x

variable {m}

/-- The geometric points of the image of `x` are the images of the geometric points of `x`. -/
theorem fibre_image (hC : C.Valid) (hD : D.Valid) (hm : m.Valid) (x : C.Cl) :
    D.fibre (m.f x) = m.fg '' C.fibre x := by
  ext z
  simp only [GCurve.mem_fibre, Set.mem_image]
  constructor
  · intro hz
    obtain ⟨y0, hy0⟩ := hC.nonempty_fibre x
    rw [GCurve.mem_fibre] at hy0
    have h1 : D.cl (m.fg y0) = D.cl z := by rw [hm.cl_fg, hy0, hz]
    obtain ⟨σ, hσ⟩ := hD.trans _ _ h1
    exact ⟨C.gal σ y0, by rw [hC.cl_gal, hy0], by rw [hm.gal_fg, hσ]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hm.cl_fg, hy]

/-- The degree of the image is at most the degree. -/
theorem deg_le (hC : C.Valid) (hD : D.Valid) (hm : m.Valid) (x : C.Cl) :
    D.deg (m.f x) ≤ C.deg x := by
  rw [← hD.ncard_fibre, ← hC.ncard_fibre, fibre_image hC hD hm]
  exact Set.ncard_image_le (hC.finite_fibre x)

/-- The image of a non-cuspidal rational point is a non-cuspidal rational point. -/
theorem rational_image (hC : C.Valid) (hD : D.Valid) (hm : m.Valid) {x : C.Cl}
    (hx : C.deg x = 1) (hnc : ¬ C.IsCusp x) : D.HasNoncuspRational :=
  ⟨m.f x, le_antisymm (hx ▸ deg_le hC hD hm x) (hD.deg_pos _), fun h => hnc (hm.cusp_of x h)⟩

end GMap

/-! ## Geometric points of `X₁(p)` and the diamond action -/

/-- Geometric points of the curves `X₁(p)` of an `X1Model`, with the Galois and diamond actions
and the data of `lem:CM`. -/
structure X1Geom (X : X1Model) : Type 1 where
  /-- the Galois group (intended: `Gal(ℚ̄/ℚ)`) -/
  Γ : Type
  /-- the geometric points `X₁(p)(ℚ̄)` -/
  Pt : ℕ → Type
  /-- the closed point below a geometric point -/
  cl : {p : ℕ} → Pt p → X.Cl p
  /-- the Galois action -/
  gal : {p : ℕ} → Γ → Pt p → Pt p
  /-- the diamond operator `⟨a⟩ : (E, P) ↦ (E, aP)` on geometric points (`p ∤ a`) -/
  gdia : {p : ℕ} → ℕ → Pt p → Pt p
  /-- for a non-cuspidal `y = (E, P)` whose curve has CM by an order `𝒪`: `#𝒪^×` -/
  autOrd : {p : ℕ} → Pt p → ℕ
  /-- `y = (E, P)`: `E` has CM by an order whose fraction field is contained in `ℚ(x)`,
  where `x = cl y` (and `E`, `P` are taken over `ℚ(x)`, as `X₁(p)` is a fine moduli space) -/
  CMIn : {p : ℕ} → Pt p → Prop

variable {X : X1Model}

/-- `X₁(p)` as a curve with geometric points. -/
abbrev X1Geom.curve (G : X1Geom X) (p : ℕ) : GCurve G.Γ :=
  ⟨X.Cl p, X.deg, X.IsCusp, G.Pt p, G.cl, G.gal⟩

/-- The facts about the geometric points of `X₁(p)` used in `lem:CM` and `lem:orbits`, for primes
`p ≥ 5`, with categories. -/
structure X1GeomLink (G : X1Geom X) : Prop where
  /-- (M) closed points of `X₁(p)` are the Galois orbits of geometric points -/
  curve_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (G.curve p).Valid
  /-- (M) `⟨a⟩` on geometric points lies over `⟨a⟩` on closed points -/
  cl_gdia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : G.Pt p), ¬ p ∣ a →
    G.cl (G.gdia a y) = X.dia a (G.cl y)
  /-- (M) `⟨ab⟩ = ⟨a⟩⟨b⟩` -/
  gdia_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (y : G.Pt p), ¬ p ∣ a → ¬ p ∣ b →
    G.gdia (a * b) y = G.gdia a (G.gdia b y)
  /-- (M) `⟨±1⟩` is the identity (`(E, P) ≅ (E, -P)` via `-1`) -/
  gdia_pm1 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : G.Pt p),
    (a % p = 1 ∨ a % p = p - 1) → G.gdia a y = y
  /-- (O, with (E) the classification of automorphisms of elliptic curves) the first part of the
  proof of `lem:CM` (the paper's own argument). With `CMIn` and `autOrd` free data, `fixed_cm`
  and `silverberg` together are exactly the inequality of `lem:CM`: `lem:CM` is assumed, in two
  parts by provenance, and `lem:orbits` is proved from it (review 2026-12-23, S3): if `⟨b⟩ ≠ 1` fixes a non-cuspidal `y = (E, P)`, there is an automorphism
  `α ≠ ±1` of `E` with `α(P) = bP`; it is unique, hence defined over `F = ℚ(x)`, so `j(E) ∈ {0,
  1728}`, `#𝒪^× = #Aut(E) ∈ {4, 6}`, and the CM field `ℚ(ζ)` lies in `F` -/
  fixed_cm : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (b : ℕ) (y : G.Pt p), ¬ p ∣ b →
    ¬ (b % p = 1 ∨ b % p = p - 1) → ¬ X.IsCusp (G.cl y) → G.gdia b y = y →
      G.CMIn y ∧ G.autOrd y ≤ 6
  /-- (E) Silverberg's bound `lem:silverberg` (`[PY, Section 1]`, `[BC, Theorem 1.1]`) with
  `δ = 1/2`, applied to `E/F`, `F = ℚ(x)`, which has the point `P` of order `p` (fine moduli):
  if the CM field lies in `F`, then `p - 1 ≤ (1/2) · #𝒪^× · [F : ℚ]` -/
  silverberg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (y : G.Pt p), ¬ X.IsCusp (G.cl y) → G.CMIn y →
    2 * (p - 1) ≤ G.autOrd y * X.deg (G.cl y)

theorem not_dvd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b :=
  fun h => (hp.dvd_mul.mp h).elim ha hb

namespace X1GeomLink

variable {G : X1Geom X} (hG : X1GeomLink G)
include hG

/-- `lem:CM` (the inequality): a non-cuspidal geometric point fixed by `⟨b⟩ ≠ 1` lies on a
closed point of degree `n ≥ (p-1)/3`. -/
theorem cm_bound {p b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hb : ¬ p ∣ b)
    (hb1 : ¬ (b % p = 1 ∨ b % p = p - 1)) {y : G.Pt p} (hnc : ¬ X.IsCusp (G.cl y))
    (hfix : G.gdia b y = y) : p - 1 ≤ 3 * X.deg (G.cl y) := by
  obtain ⟨hcm, h6⟩ := hG.fixed_cm hp h5 b y hb hb1 hnc hfix
  have h1 := hG.silverberg hp h5 y hnc hcm
  have h2 : G.autOrd y * X.deg (G.cl y) ≤ 6 * X.deg (G.cl y) := Nat.mul_le_mul_right _ h6
  omega

/-- `⟨a⟩^k = ⟨a^k⟩`. -/
theorem gdia_iterate {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (y : G.Pt p) :
    ∀ k, (G.gdia a)^[k] y = G.gdia (a ^ k) y
  | 0 => by
    rw [Function.iterate_zero_apply, pow_zero,
      hG.gdia_pm1 hp h5 1 y (Or.inl (Nat.one_mod_eq_one.mpr (by omega)))]
  | k + 1 => by
    rw [Function.iterate_succ_apply', gdia_iterate hp h5 ha y k, pow_succ',
      hG.gdia_mul hp h5 a (a ^ k) y ha (fun h => ha (hp.dvd_of_dvd_pow h))]

/-- On a non-cuspidal closed point of degree `n` with `3n < p - 1`, every geometric point has
exact period `ord(a)` under `⟨a⟩`. -/
theorem period {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) {y : G.Pt p}
    (hnc : ¬ X.IsCusp (G.cl y)) (hsmall : 3 * X.deg (G.cl y) < p - 1) (k : ℕ) :
    (G.gdia a)^[k] y = y ↔ ordDelta p a ∣ k := by
  rw [hG.gdia_iterate hp h5 ha y k, ← (ordDelta_spec hp ha).2 k]
  constructor
  · intro hfix
    by_contra hne
    have := hG.cm_bound hp h5 (fun h => ha (hp.dvd_of_dvd_pow h)) hne hnc hfix
    omega
  · intro h
    exact hG.gdia_pm1 hp h5 _ y h

/-! ### Consequences for the diamond operators on closed points -/


/-- `⟨ab⟩ = ⟨a⟩⟨b⟩` on closed points (geometric points exist over every closed point). -/
theorem dia_mul_cl {p a b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (x : X.Cl p) : X.dia (a * b) x = X.dia a (X.dia b x) := by
  obtain ⟨y, hy⟩ := (hG.curve_valid hp h5).nonempty_fibre x
  rw [GCurve.mem_fibre] at hy
  change G.cl y = x at hy
  subst hy
  rw [← hG.cl_gdia hp h5 b y hb, ← hG.cl_gdia hp h5 a _ ha,
    ← hG.cl_gdia hp h5 (a * b) y (not_dvd_mul hp ha hb), hG.gdia_mul hp h5 a b y ha hb]

/-- `⟨±1⟩ = 1` on closed points. -/
theorem dia_pm1_cl {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h1 : a % p = 1 ∨ a % p = p - 1)
    (x : X.Cl p) : X.dia a x = x := by
  have ha : ¬ p ∣ a := by
    intro h
    rw [Nat.mod_eq_zero_of_dvd h] at h1
    omega
  obtain ⟨y, hy⟩ := (hG.curve_valid hp h5).nonempty_fibre x
  rw [GCurve.mem_fibre] at hy
  change G.cl y = x at hy
  subst hy
  rw [← hG.cl_gdia hp h5 a y ha, hG.gdia_pm1 hp h5 a y h1]

/-- `⟨a⟩^k = ⟨a^k⟩` on closed points. -/
theorem dia_iterate_cl {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (x : X.Cl p) :
    ∀ k, (X.dia a)^[k] x = X.dia (a ^ k) x
  | 0 => by
    rw [Function.iterate_zero_apply, pow_zero,
      hG.dia_pm1_cl hp h5 (Or.inl (Nat.one_mod_eq_one.mpr (by omega)))]
  | k + 1 => by
    rw [Function.iterate_succ_apply', dia_iterate_cl hp h5 ha x k, pow_succ',
      hG.dia_mul_cl hp h5 ha (fun h => ha (hp.dvd_of_dvd_pow h))]

/-- `⟨a⟩` depends only on `±a mod p`, on closed points. -/
theorem dia_congr_cl {p a b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hb : ¬ p ∣ b)
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -b) (x : X.Cl p) : X.dia a x = X.dia b x := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have ha : ¬ p ∣ a := by
    rw [← ZMod.natCast_eq_zero_iff]
    rcases h with h | h <;> rw [h]
    · exact hb0
    · exact neg_ne_zero.mpr hb0
  set b' := b ^ (p - 2) with hb'
  have hb'd : ¬ p ∣ b' := fun h => hb (hp.dvd_of_dvd_pow h)
  have hinv : ((b' * b : ℕ) : ZMod p) = 1 := by
    rw [hb', Nat.cast_mul, Nat.cast_pow, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hb0
  have hab : ((a * b' : ℕ) : ZMod p) = 1 ∨ ((a * b' : ℕ) : ZMod p) = -1 := by
    have e : ((a * b' : ℕ) : ZMod p) = (a : ZMod p) * b' := by push_cast; ring
    have e2 : (b : ZMod p) * b' = 1 := by rw [← hinv]; push_cast; ring
    rcases h with h | h
    · left; rw [e, h, e2]
    · right; rw [e, h, neg_mul, e2]
  calc X.dia a x = X.dia a (X.dia (b' * b) x) := by
        rw [hG.dia_pm1_cl hp h5 (Or.inl ((mod_eq_one_iff hp2 _).mpr hinv))]
    _ = X.dia (a * (b' * b)) x := (hG.dia_mul_cl hp h5 ha (not_dvd_mul hp hb'd hb) x).symm
    _ = X.dia ((a * b') * b) x := by rw [mul_assoc]
    _ = X.dia (a * b') (X.dia b x) := hG.dia_mul_cl hp h5 (not_dvd_mul hp ha hb'd) hb x
    _ = X.dia b x := hG.dia_pm1_cl hp h5 (by
          rcases hab with h1 | h1
          · exact Or.inl ((mod_eq_one_iff hp2 _).mpr h1)
          · exact Or.inr ((mod_eq_pred_iff hp2 _).mpr h1)) _

end X1GeomLink

/-! ## The definitions replacing abstract data of `GlobalCore` -/

/-- `S_new(d)`: the primes `p` such that `X₁(p)` has a non-cuspidal closed point of degree `d`. -/
def Snew (X : X1Model) (d : ℕ) : Set ℕ := {p | ∃ x : X.Cl p, ¬ X.IsCusp x ∧ X.deg x = d}

/-- There is a non-cuspidal closed point of `X₁(p)` of degree `d` fixed by `⟨a⟩`. -/
def FixedPt (X : X1Model) (p a d : ℕ) : Prop :=
  ∃ x : X.Cl p, ¬ X.IsCusp x ∧ X.deg x = d ∧ X.dia a x = x

/-- `S(d) ⊆ ⋃_{d' ∣ d} S_new(d')` for the model (from `X1Link`, i.e. `sec:trace`). -/
theorem S_sub_Snew (hX : X1Link X) {d p : ℕ} (h : p ∈ S d) : ∃ d', d' ∣ d ∧ p ∈ Snew X d' := by
  obtain ⟨_, ⟨w⟩⟩ := h
  exact ⟨X.deg (X.pt w), hX.pt_deg_dvd w, X.pt w, hX.pt_not_cusp w, rfl⟩

/-- `lem:orbits` b) with `H = ⟨a⟩`: if a non-cuspidal closed point of degree `d` with
`3d < p - 1` is fixed by `⟨a⟩`, then `⟨a⟩` acts freely on its `d` geometric points, with orbits
of length `ord(a)`, so `ord(a) ∣ d`. -/
theorem orbits {G : X1Geom X} (hG : X1GeomLink G) {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬ p ∣ a) (hfix : FixedPt X p a d) (h3 : 3 * d < p - 1) : ordDelta p a ∣ d := by
  classical
  obtain ⟨x, hnc, hdeg, hx⟩ := hfix
  have hV := hG.curve_valid hp h5
  have hfin := hV.finite_fibre x
  have hmem : ∀ y, y ∈ hfin.toFinset ↔ G.cl y = x := fun y => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hcard : hfin.toFinset.card = d := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact (hV.ncard_fibre x).trans hdeg
  rw [← hcard]
  refine free_orbit_dvd (f := G.gdia a) (ordDelta_spec hp ha).1 _ ?_ ?_
  · intro y hy
    rw [hmem] at hy ⊢
    rw [hG.cl_gdia hp h5 a y ha, hy, hx]
  · intro y hy k
    rw [hmem] at hy
    subst hy
    exact hG.period hp h5 ha hnc (by rw [hdeg]; exact h3) k

/-! ## Quotients: `X₀(p)` and `X_H` -/

/-- The curves `X₀(p)` and `X_H` (intended: `H ⊆ Δ(p)` the subgroup on which all the strange
characters are trivial, of order `(p-1)/(2 str(p))`, as in `prop:DS75` c)), a generator `gH p` of
`H`, and the quotient maps. -/
structure X1Quot {X : X1Model} (G : X1Geom X) : Type 1 where
  /-- `X₀(p)` -/
  X0 : ℕ → GCurve G.Γ
  /-- `X₁(p) → X₀(p) = X₁(p)/Δ(p)` -/
  pi0 : ∀ p, GMap (G.curve p) (X0 p)
  /-- `X_H` -/
  XH : ℕ → GCurve G.Γ
  /-- `X₁(p) → X_H` on closed points -/
  piH : ∀ p, X.Cl p → (XH p).Cl
  /-- `X₁(p) → X_H` on geometric points -/
  piHg : ∀ p, G.Pt p → (XH p).Pt
  /-- an integer whose class generates `H ⊆ Δ(p)` -/
  gH : ℕ → ℕ
  /-- `X_H → X₀(p)` -/
  rhoH : ∀ p, GMap (XH p) (X0 p)

/-- `X₁(p) → X_H` as a morphism on closed and geometric points. -/
def X1Quot.piHmap {X : X1Model} {G : X1Geom X} (Q : X1Quot G) (p : ℕ) :
    GMap (G.curve p) (Q.XH p) :=
  ⟨Q.piH p, Q.piHg p⟩

/-- (M) The facts about the quotients used below, for primes `p ≥ 5`. -/
structure X1QuotLink {X : X1Model} {G : X1Geom X} (Q : X1Quot G) : Prop where
  /-- closed points of `X₀(p)` and `X_H` are Galois orbits of geometric points -/
  X0_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.X0 p).Valid
  XH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.XH p).Valid
  /-- the quotient maps are morphisms over `ℚ` (cusps pull back to cusps) -/
  pi0_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.pi0 p).Valid
  rhoH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.rhoH p).Valid
  piH_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.piHmap p).Valid
  /-- `X_H = X₁(p)/H` with `H = ⟨gH p⟩`: two geometric points of `X₁(p)` have the same image on
  `X_H` iff they lie in the same `H`-orbit -/
  piH_orbit : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y y' : G.Pt p,
    Q.piHg p y = Q.piHg p y' ↔ ∃ k, y' = (G.gdia (Q.gH p))^[k] y
  /-- `X₁(p) → X₀(p)` is invariant under the diamond operators (`X₀(p) = X₁(p)/Δ(p)`) -/
  pi0_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (b : ℕ) (y : G.Pt p), ¬ p ∣ b →
    (Q.pi0 p).fg (G.gdia b y) = (Q.pi0 p).fg y

variable {G : X1Geom X}

/-- `X₀(p)` has a non-cuspidal rational point. -/
def X0Rat (Q : X1Quot G) (p : ℕ) : Prop := (Q.X0 p).HasNoncuspRational

/-- There is a non-cuspidal closed point of `X₁(p)` of degree `d` whose image on `X_H` has
degree `e`. -/
def ImageOnXH (Q : X1Quot G) (p d e : ℕ) : Prop :=
  ∃ x : X.Cl p, ¬ X.IsCusp x ∧ X.deg x = d ∧ (Q.XH p).deg (Q.piH p x) = e

/-- The single-orbit step of the proof of `prop:medium`: if a non-cuspidal closed point of
degree `d = ord(a)`, `3d < p - 1`, is fixed by `⟨a⟩`, its `d` geometric points form one orbit of
`⟨a⟩`, so they all map to the same geometric point of `X₀(p)`, and its image on `X₀(p)` is a
non-cuspidal rational point. -/
theorem single_orbit (hG : X1GeomLink G) {Q : X1Quot G} (hQ : X1QuotLink Q) {p a d : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (hfix : FixedPt X p a d) (h3 : 3 * d < p - 1)
    (hord : ordDelta p a = d) : X0Rat Q p := by
  classical
  obtain ⟨x, hnc, hdeg, hx⟩ := hfix
  have hV := hG.curve_valid hp h5
  have hfin := hV.finite_fibre x
  have hmem : ∀ y, y ∈ hfin.toFinset ↔ G.cl y = x := fun y => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hcard : hfin.toFinset.card = d := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact (hV.ncard_fibre x).trans hdeg
  have hmaps : ∀ y ∈ hfin.toFinset, G.gdia a y ∈ hfin.toFinset := by
    intro y hy
    rw [hmem] at hy ⊢
    rw [hG.cl_gdia hp h5 a y ha, hy, hx]
  have hper : ∀ y ∈ hfin.toFinset, ∀ k, (G.gdia a)^[k] y = y ↔ ordDelta p a ∣ k := by
    intro y hy k
    rw [hmem] at hy
    subst hy
    exact hG.period hp h5 ha hnc (by rw [hdeg]; exact h3) k
  obtain ⟨y0, hy0⟩ := hV.nonempty_fibre x
  have hy0' : y0 ∈ hfin.toFinset := (hmem y0).mpr hy0
  have horb := eq_orbitOf_of_card hmaps hper (hcard.trans hord.symm) hy0'
  -- all the geometric points of `x` map to the image of `y0`
  have hit : ∀ i, (Q.pi0 p).fg ((G.gdia a)^[i] y0) = (Q.pi0 p).fg y0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hQ.pi0_dia hp h5 a _ ha, ih]
  have himg : (Q.pi0 p).fg '' (G.curve p).fibre x = {(Q.pi0 p).fg y0} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ hfin.toFinset := (hmem y).mpr hy
      rw [horb] at hy'
      simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy'
      obtain ⟨i, _, rfl⟩ := hy'
      exact hit i
    · rintro rfl
      exact ⟨y0, hy0, rfl⟩
  have hX0 := hQ.X0_valid hp h5
  have hpi := hQ.pi0_valid hp h5
  refine ⟨(Q.pi0 p).f x, ?_, fun h => hnc (hpi.cusp_of x h)⟩
  rw [← hX0.ncard_fibre, GMap.fibre_image hV hX0 hpi x, himg, Set.ncard_singleton]

/-- The step `image_deg_one` of the proofs of `prop:medium` and `prop:large`: if the image on
`X_H` of a non-cuspidal closed point of `X₁(p)` has degree `1`, it is a non-cuspidal rational point
of `X_H`, and its image on `X₀(p)` is a non-cuspidal rational point. -/
theorem image_deg_one {Q : X1Quot G} (hQ : X1QuotLink Q) {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (h : ImageOnXH Q p d 1) : X0Rat Q p := by
  obtain ⟨x, hnc, -, h1⟩ := h
  exact GMap.rational_image (hQ.XH_valid hp h5) (hQ.X0_valid hp h5) (hQ.rhoH_valid hp h5) h1
    (fun hc => hnc ((hQ.piH_valid hp h5).cusp_of x hc))

/-- The image on `X_H = X₁(p)/⟨gH⟩` of a non-cuspidal closed point `x` fixed by `⟨gH⟩`, with
`3 deg x < p - 1`: `⟨gH⟩` acts freely on the `deg x` geometric points of `x`, with orbits of length
`ord(gH)`, and the geometric points of the image are these orbits, so
`deg(π x) · ord(gH) = deg x` (the "pullback" statement of `lem:orbits` b) for `H = ⟨gH⟩`). -/
theorem deg_piH_mul (hG : X1GeomLink G) {Q : X1Quot G} (hQ : X1QuotLink Q) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ Q.gH p) {x : X.Cl p} (hnc : ¬ X.IsCusp x)
    (hfix : X.dia (Q.gH p) x = x) (h3 : 3 * X.deg x < p - 1) :
    (Q.XH p).deg (Q.piH p x) * ordDelta p (Q.gH p) = X.deg x := by
  classical
  set a := Q.gH p
  set o := ordDelta p a
  have hV := hG.curve_valid hp h5
  have hXH := hQ.XH_valid hp h5
  have hpi := hQ.piH_valid hp h5
  have hfin := hV.finite_fibre x
  set s := hfin.toFinset
  have hmem : ∀ y, y ∈ s ↔ G.cl y = x := fun y => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hcard : s.card = X.deg x := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hV.ncard_fibre x
  have hmaps : ∀ y ∈ s, G.gdia a y ∈ s := by
    intro y hy
    rw [hmem] at hy ⊢
    rw [hG.cl_gdia hp h5 a y ha, hy, hfix]
  have hper : ∀ y ∈ s, ∀ k, (G.gdia a)^[k] y = y ↔ o ∣ k := by
    intro y hy k
    rw [hmem] at hy
    subst hy
    exact hG.period hp h5 ha hnc h3 k
  have ho : 0 < o := (ordDelta_spec hp ha).1
  -- the image
  set t := s.image (Q.piHg p)
  have hdeg : (Q.XH p).deg (Q.piH p x) = t.card := by
    rw [← hXH.ncard_fibre]
    change ((Q.XH p).fibre ((Q.piHmap p).f x)).ncard = _
    rw [GMap.fibre_image hV hXH hpi x]
    change (Q.piHg p '' (G.curve p).fibre x).ncard = _
    have hset : Q.piHg p '' (G.curve p).fibre x = ↑t := by
      rw [Finset.coe_image, Set.Finite.coe_toFinset]
    rw [hset, Set.ncard_coe_finset]
  -- each fibre of `s → t` is one orbit
  have hfib : ∀ b ∈ t, (s.filter (fun y => Q.piHg p y = b)).card = o := by
    intro b hb
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hb
    have heq : s.filter (fun y => Q.piHg p y = Q.piHg p y0) = orbitOf (G.gdia a) o y0 := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, hy⟩
        obtain ⟨k, rfl⟩ := (hQ.piH_orbit hp h5 y0 y).mp hy.symm
        simp only [orbitOf, Finset.mem_image, Finset.mem_range]
        refine ⟨k % o, Nat.mod_lt _ ho, ?_⟩
        exact Function.IsPeriodicPt.iterate_mod_apply ((hper y0 hy0 o).mpr dvd_rfl) k
      · intro hy
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact ⟨iterate_mem hmaps hy0 i, ((hQ.piH_orbit hp h5 y0 _).mpr ⟨i, rfl⟩).symm⟩
    rw [heq]
    exact (orbitOf_sub_card hmaps hper hy0).2
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Q.piHg p) (s := s) (t := t)
    (fun y hy => Finset.mem_image_of_mem _ hy)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  rw [hdeg, ← hcard, hsum]

end Paper57.Stage2.Global
