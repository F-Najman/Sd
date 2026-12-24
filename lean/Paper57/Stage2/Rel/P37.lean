import Paper57.Stage2.Stab.Core
import Paper57.Stage2.Rel.Table37

/-!
# Paper 57, Stage 2, track A5: `prop_37_nonic` (the first part of `Prop37Rest`)

Paper: `sections/06_exceptions.tex`, proof of `prop:37`, second paragraph (`Z ∈ {O₉, SS₉}`,
`h = ⟨4⟩` of order `9`: after `hD = D`, `c = 0`, `d = 9`, "by `lem:orbits` the support of `D` is a
single orbit of `⟨4⟩`, so the image of `D` on `X₀(37)` is a non-cuspidal rational point"). The paper
ends with a `5`-adic argument; here it ends with a computation, the route found by the review of
track A2 (`review/2026-12-23-stage2-A2-adversarial.md`, Question 2): the closed points of `X₁(37)`
over the two non-cuspidal rational points of `X₀(37)` (`[MSD, Section 5]`) have degree `6` or `18`
(`degree09/P37/logs/rational_isogeny_fibers.log`; the paper lists this computation among those not
used, `07_computations.tex`), so none has degree `9`.

Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison,
(F) finite computational evidence.

Imports `Stab.Core` (A2's `StabInputs`, C's quotient model) and the generated `Rel.Table37` only, so
it sits no deeper than `Rel.Core` (`Rel.Local7` imports it next to `Rel.Core`).

* `single_orbit_image`: C's `single_orbit` with the conclusion about the given closed point (its
  image on `X₀(p)` has degree `1` and is not a cusp).
* `P37Inputs` (data, (E), (F)+(M)): the two non-cuspidal rational points of `X₀(37)` on C's model
  `S.Q.X0 37`, `[MSD]` (E), and the fibre degrees (F)+(M).
* Proved: **`prop_37_nonic_of`** (exact type of the field `prop_37_nonic` of `LocalInputs5`/`6`).
-/

namespace Paper57.Stage2.Rel

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab

variable {X : X1Model}

/-- C's `single_orbit` (`Global/Geom.lean`), with the conclusion about the given closed point: if a
non-cuspidal closed point `x` of degree `d = ord(a)`, `3d < p - 1`, is fixed by `⟨a⟩`, its `d`
geometric points form one orbit of `⟨a⟩`, so they all map to one geometric point of `X₀(p)`, and the
image of `x` on `X₀(p)` is a non-cuspidal point of degree `1`. (The proof is C's.) -/
theorem single_orbit_image {G : X1Geom X} (hG : X1GeomLink G) {Q : X1Quot G} (hQ : X1QuotLink Q)
    {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) {x : X.Cl p} (hnc : ¬ X.IsCusp x)
    (hx : X.dia a x = x) (h3 : 3 * X.deg x < p - 1) (hord : ordDelta p a = X.deg x) :
    (Q.X0 p).deg ((Q.pi0 p).f x) = 1 ∧ ¬ (Q.X0 p).IsCusp ((Q.pi0 p).f x) := by
  classical
  have hV := hG.curve_valid hp h5
  have hfin := hV.finite_fibre x
  have hmem : ∀ y, y ∈ hfin.toFinset ↔ G.cl y = x := fun y => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hcard : hfin.toFinset.card = X.deg x := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hV.ncard_fibre x
  have hmaps : ∀ y ∈ hfin.toFinset, G.gdia a y ∈ hfin.toFinset := by
    intro y hy
    rw [hmem] at hy ⊢
    rw [hG.cl_gdia hp h5 a y ha, hy, hx]
  have hper : ∀ y ∈ hfin.toFinset, ∀ k, (G.gdia a)^[k] y = y ↔ ordDelta p a ∣ k := by
    intro y hy k
    rw [hmem] at hy
    subst hy
    exact hG.period hp h5 ha hnc h3 k
  obtain ⟨y0, hy0⟩ := hV.nonempty_fibre x
  have hy0' : y0 ∈ hfin.toFinset := (hmem y0).mpr hy0
  have horb := eq_orbitOf_of_card hmaps hper (hcard.trans hord.symm) hy0'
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
  refine ⟨?_, fun h => hnc (hpi.cusp_of x h)⟩
  rw [← hX0.ncard_fibre, GMap.fibre_image hV hX0 hpi x, himg, Set.ncard_singleton]

/-- The inputs of `prop_37_nonic_of`, on C's quotient model `S.Q` of A2's `StabInputs S`. -/
structure P37Inputs (X : X1Model) (F : F2Model) (R : RedModel X F) (S : StabInputs X F R) :
    Type 1 where
  /-- Abstract data: the two non-cuspidal rational points of `X₀(37)` (`i = 0`: `j = -7·11³`,
  `i = 1`: `j = -7·137³·2083³`; `Table37.j37`). -/
  z37 : Fin 2 → (S.Q.X0 37).Cl
  /-- (E) `[MSD, Section 5]` (Mazur–Swinnerton-Dyer): every non-cuspidal rational point of
  `X₀(37)` is one of the two points `z37 i`. -/
  msd37 : ∀ z : (S.Q.X0 37).Cl, (S.Q.X0 37).deg z = 1 → ¬ (S.Q.X0 37).IsCusp z → ∃ i, z = z37 i
  /-- (F) + (M) the fibres (`Table37`, `degree09/P37/logs/rational_isogeny_fibers.log` lines 1–2,
  from `degree09/P37/rational_isogeny_fibers.m`; cross-checked by the review of A2,
  `review/stage2-scratch-A2/x0_37_fibres.sage`): every non-cuspidal closed point of `X₁(37)` over
  `z37 i` has degree `fibDeg37 i` (`6` over `j = -7·11³`, three such points; `18` over
  `j = -7·137³·2083³`, one point). (M): the closed points over `(E, C)` are the Galois orbits of the
  `x`-coordinates of the `36` points of order `37` of `C` (`j ≠ 0, 1728`), i.e. the irreducible
  factors of degree `≤ 18` of the `37`-division polynomial of a model of `E` over `ℚ` (the record
  `1225h1`, `1225h2`); `Table37` keeps exactly these factors (their degrees sum to `18`). -/
  fib37 : ∀ (i : Fin 2) (x : X.Cl 37), ¬ X.IsCusp x → (S.Q.pi0 37).f x = z37 i →
    X.deg x = fibDeg37 i.val

/-- (finite, kernel) No fibre degree is `9`. -/
theorem fibDeg37_ne_9 : ∀ i : Fin 2, fibDeg37 i.val ≠ 9 := by decide

/-- (finite, kernel) `⟨4⟩` has order `9` in `Δ(37)`; `37 ∤ 4`. -/
theorem ord_37_4 : ordDelta 37 4 = 9 ∧ ¬ 37 ∣ 4 := by decide

/-- **The field `prop_37_nonic`** (the first part of `Prop37Rest`): for `d = 9`, the closed point
`x` of a witness of order `37` is not fixed by `⟨4⟩`.

Proof: if `⟨4⟩ x = x`, then `ord⟨4⟩ = 9` divides `deg x` (C's `orbits`, `lem:orbits` with
`lem:CM`, as `3 deg x ≤ 27 < 36`), and `deg x ∣ 9`, so `deg x = 9`; the `9` geometric points form a
single free orbit of `⟨4⟩` and the image of `x` on `X₀(37)` is a non-cuspidal rational point
(`single_orbit_image`), one of the two points of `[MSD]`; but the closed points over them have
degree `6` or `18` (`fib37`). -/
theorem prop_37_nonic_of {F : F2Model} {R : RedModel X F} (S : StabInputs X F R) (hX : X1Link X)
    (I : P37Inputs X F R S) : ∀ w : PointOfOrder 9 37, X.dia 4 (X.pt w) ≠ X.pt w := by
  intro w hfix
  have hp : (37 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 37 := by norm_num
  obtain ⟨hord, h4⟩ := ord_37_4
  have hnc := hX.pt_not_cusp w
  have hdvd9 : X.deg (X.pt w) ∣ 9 := hX.pt_deg_dvd w
  have hle : X.deg (X.pt w) ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd9
  have h9 : ordDelta 37 4 ∣ X.deg (X.pt w) :=
    orbits S.geom hp h5 h4 ⟨X.pt w, hnc, rfl, hfix⟩ (by omega)
  rw [hord] at h9
  have hdeg : X.deg (X.pt w) = 9 := Nat.dvd_antisymm hdvd9 h9
  obtain ⟨h1, hc⟩ := single_orbit_image S.geom S.quot hp h5 h4 hnc hfix (by omega)
    (by rw [hord, hdeg])
  obtain ⟨i, hi⟩ := I.msd37 _ h1 hc
  have := I.fib37 i (X.pt w) hnc hi
  rw [hdeg] at this
  exact fibDeg37_ne_9 i this.symm

/-! ## Degenerate models

* `X₀(37)` without non-cuspidal rational points in the model: `msd37` holds for any `z37`, but then
  `single_orbit_image` shows that no non-cuspidal closed point of degree `9` of `X₁(37)` is fixed by
  `⟨4⟩` (`no_fixed_of_no_rational`), which is the statement itself: the content then sits in C's
  (M) `X1QuotLink` (that `S.Q.X0 37` is the real `X₀(37)`) and (E) `[MSD]`.
* `z37` pointing at points with junk fibres: `fib37` is a statement about the actual closed points of
  `X₁(37)` over `z37 i` in the model, and `msd37` ties `z37` to all non-cuspidal rational points.
-/

theorem no_fixed_of_no_rational {F : F2Model} {R : RedModel X F} (S : StabInputs X F R)
    (h0 : ∀ z : (S.Q.X0 37).Cl, (S.Q.X0 37).deg z = 1 → (S.Q.X0 37).IsCusp z)
    {x : X.Cl 37} (hnc : ¬ X.IsCusp x) (hdeg : X.deg x = 9) : X.dia 4 x ≠ x := by
  intro hfix
  have hp : (37 : ℕ).Prime := by norm_num
  obtain ⟨hord, h4⟩ := ord_37_4
  obtain ⟨h1, hc⟩ := single_orbit_image S.geom S.quot hp (by norm_num) h4 hnc hfix (by omega)
    (by rw [hord, hdeg])
  exact hc (h0 _ h1)

end Paper57.Stage2.Rel
