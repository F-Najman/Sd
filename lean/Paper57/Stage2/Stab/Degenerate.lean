import Paper57.Stage2.Stab.Core

/-!
# Paper 57, Stage 2, track A2: degenerate-model tests

Kernel-checked consequences of the inputs showing that degenerate auxiliary models do not satisfy
them (so the inputs cannot be made cheap by such a choice):

* `pic_nontrivial`: `Pic p` is not trivial (`X1PicLink`: the class of `c₀` has degree `1`).
* `cls_rat_cusps_ne`: for a rational cusp `c` and `⟨a⟩ ≠ 1`, `[⟨a⟩c] ≠ [c]` in `Pic p` (from
  `lem:closed` with `gon p > 1` and the free action on rational cusps). So a "degree-only" Pic
  (e.g. `Pic = ℤ`, `cls x = deg x`, which satisfies `X1PicLink`, `X1PicDia`, `LemFiniteGen`,
  `J1_finite` and `red_inj` trivially) violates `closed`.
* `red_rat_cusp_moves`: for a rational cusp `c`, `⟨a⟩ ≠ 1` with `(⟨a⟩ - 1) J₁(p)(ℚ)` finite and
  `gon p > 1`: `⟨a⟩` does not fix the reduction of `c` (from `lem:stabgen` with `D = c`, `C = 0`).
  So a trivial diamond action on `X₁(p)_{𝔽₂}`, or a reduction map collapsing the rational cusps,
  violates the inputs (`StabInputs` with `RedLink`); in particular `frob2`, `StabFix` and the
  hypotheses `hZ = Z` cannot be trivialised by `F.dia = id`.
* `dia_rat_cusp_ne`: the diamond action on rational cusps is not trivial (`RatCuspLink.rat_free`).
-/

namespace Paper57.Stage2.Stab

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- `Pic p` is not a trivial group. -/
theorem pic_nontrivial (S : StabInputs X F R) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    S.P.cls (S.P.c0 p) ≠ 0 := by
  intro h
  have h1 := S.pic.pdeg_cls hp h5 (S.P.c0 p)
  rw [h, map_zero, S.pic.c0_deg hp h5] at h1
  norm_num at h1

/-- The diamond action on rational cusps is not trivial. -/
theorem dia_rat_cusp_ne (S : StabInputs X F R) {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬ p ∣ a) (ha1 : ¬ (a % p = 1 ∨ a % p = p - 1)) {c : X.Cl p} (hc : S.RC.IsRat c) :
    X.dia a c ≠ c := fun h => ha1 ((S.ratCusp p hp h5).rat_free a c ha hc h)

/-- In `Pic p`, `[⟨a⟩c] ≠ [c]` for a rational cusp `c` and `⟨a⟩ ≠ 1` (if `gon p > 1`). -/
theorem cls_rat_cusps_ne (S : StabInputs X F R) {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬ p ∣ a) (ha1 : ¬ (a % p = 1 ∨ a % p = p - 1)) (hg : 1 < S.gon p) {c : X.Cl p}
    (hc : S.RC.IsRat c) : S.P.cls (X.dia a c) ≠ S.P.cls c := by
  intro h
  have hRC := S.ratCusp p hp h5
  have hd1 : X.divDeg ({X.dia a c} : Multiset (X.Cl p)) = 1 := by
    simp [X1Model.divDeg, hRC.rat_deg _ (hRC.rat_dia a c ha hc)]
  have hd2 : X.divDeg ({c} : Multiset (X.Cl p)) = 1 := by
    simp [X1Model.divDeg, hRC.rat_deg _ hc]
  have heq := S.closed hp h5 {X.dia a c} {c} (hd1.trans hd2.symm)
    (by simp [X1Pic.divCls, h]) (by rw [hd1]; exact hg)
  exact dia_rat_cusp_ne S hp h5 ha ha1 hc (Multiset.singleton_inj.mp heq)

/-- `⟨a⟩ ≠ 1` with `(⟨a⟩ - 1) J₁(p)(ℚ)` finite moves the reduction of every rational cusp (if
`gon p > 1`): otherwise `lem:stabgen` (`D = c`, `C = 0`, `α = ⟨a⟩ - 1`) gives `⟨a⟩c = c`. -/
theorem red_rat_cusp_moves (S : StabInputs X F R) (hR : RedLink R) {p a : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (ha1 : ¬ (a % p = 1 ∨ a % p = p - 1))
    (hfin : S.P.DiamondFinite p a) (hg : 1 < S.gon p) {c : X.Cl p} (hc : S.RC.IsRat c) :
    (R.red c).map (F.dia a) ≠ R.red c := by
  intro h
  have hRC := S.ratCusp p hp h5
  have h1p : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hfin' : (alphaH S.P p [a] [1] '' S.P.J p).Finite := by
    have : ⇑(alphaH S.P p [a] [1]) = fun c => S.P.diaP p a c - c := by
      funext c
      simp [alphaH, sumH, S.picDia.diaP_one hp h5]
    rw [this]; exact hfin
  have key := stabgen S.pic S.geom (S.redPic p hp h5) S.closed hp h5 (gs := [a]) (gs' := [1]) rfl
    (by simpa using ha) (by simpa using h1p) hfin' {c} 0 ?kill ?gon
  case kill =>
    congr 1
    simp only [actD_singleton, map_dia_one S.geom hp h5, Multiset.map_singleton,
      Multiset.map_zero, add_zero, Multiset.singleton_bind]
    rw [hR.red_dia a c, h]
  case gon =>
    simp [X1Model.divDeg, hRC.rat_deg _ hc]; exact hg
  simp only [actD_singleton, map_dia_one S.geom hp h5, Multiset.map_singleton,
    Multiset.map_zero, add_zero] at key
  exact dia_rat_cusp_ne S hp h5 ha ha1 hc (Multiset.singleton_inj.mp key)

end Paper57.Stage2.Stab
