import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-!
# Paper 57, Stage 4: diamond operators on Tate normal forms

For a field `F`, a prime `p ≥ 5` (`DiaOK p a`: `4 ≤ p`, `p` prime, `p ∤ a`) and `p ∤ a`, the diamond operator `⟨a⟩ : (E, P) ↦ (E, aP)`
on Tau Ceti's Tate normal forms of exact order `p` (`tateNormalFormExactOrder F p`, the `F`-points of `Y₁(p)`):
`tdia a (b, c)` is the Tate normal form of `(E_{b,c}, a • (0, 0))`. Proved: `⟨ab⟩ = ⟨a⟩⟨b⟩` (`tdia_mul`),
`⟨a⟩ = id` for `a ≡ ±1 (mod p)` (`tdia_of_mod_one`, `tdia_of_mod_neg`), and compatibility with every field
homomorphism (`tdia_map`).
-/

namespace Paper57.Stage4.Geom

open TauCeti TauCeti.PointedWeierstrassCurve WeierstrassCurve

section Field

variable {F : Type*} [Field F] [DecidableEq F]

/-- `(E, P) ↦ (E, a P)`. -/
def pdia (a : ℕ) (X : PointedWeierstrassCurve F) : PointedWeierstrassCurve F := ⟨X.curve, a • X.point⟩

theorem pdia_mem {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) {X : PointedWeierstrassCurve F}
    (hX : X ∈ exactOrder F p) : pdia a X ∈ exactOrder F p := by
  obtain ⟨hE, hN⟩ := (mem_exactOrder_iff X).mp hX
  refine (mem_exactOrder_iff _).mpr ⟨hE, ?_⟩
  change addOrderOf (a • X.point) = p
  rw [Nat.Coprime.addOrderOf_nsmul (by rw [hN]; exact (Nat.Prime.coprime_iff_not_dvd hp).mpr ha), hN]

theorem smul_pdia (C : VariableChange F) (a : ℕ) (X : PointedWeierstrassCurve F) :
    C • pdia a X = pdia a (C • X) := by
  have h := smul_mk_zsmul_point C X (a : ℤ)
  simp only [natCast_zsmul] at h
  exact h

theorem pdia_pdia (a b : ℕ) (X : PointedWeierstrassCurve F) : pdia a (pdia b X) = pdia (a * b) X := by
  unfold pdia
  rw [mul_nsmul']

/-- The pointed Tate normal form of a pair of exact order `p`. -/
noncomputable def tnfX {p : ℕ} (c : tateNormalFormExactOrder F p) : PointedWeierstrassCurve F :=
  tateNormalForm c.1.1 (mem_tateNormalFormExactOrder_iff.mp c.2).1

theorem tnfX_mem {p : ℕ} (c : tateNormalFormExactOrder F p) : tnfX c ∈ exactOrder F p :=
  (mem_tateNormalFormExactOrder_iff.mp c.2).2

theorem tnf_tnfX {p : ℕ} (c : tateNormalFormExactOrder F p) : (tnfX c).tateNormalFormCoeffs = c.1 :=
  tateNormalFormCoeffs_tateNormalForm _ _

theorem nsmul_ne_zero_of_mem {p : ℕ} (hp : 4 ≤ p) {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F p)
    {n : ℕ} (hn₀ : n ≠ 0) (hn : n < 4) : n • X.point ≠ 0 :=
  nsmul_ne_zero_of_lt_addOrderOf hn₀ (((mem_exactOrder_iff X).mp hX).2 ▸ hn.trans_le hp)

/-- The Tate normal form of `(E, aP)` only depends on the isomorphism class of `(E, P)`: computed on the Tate normal
form of `(E, P)` it is the same. -/
theorem tnf_pdia_tnfX {p : ℕ} (hp : 4 ≤ p) (a : ℕ) {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F p)
    (hc : X.tateNormalFormCoeffs ∈ tateNormalFormExactOrder F p) :
    (pdia a (tnfX ⟨X.tateNormalFormCoeffs, hc⟩)).tateNormalFormCoeffs = (pdia a X).tateNormalFormCoeffs := by
  classical
  obtain ⟨hb, C, hC⟩ := exists_smul_eq_tateNormalForm X (nsmul_ne_zero_of_mem hp hX two_ne_zero (by norm_num))
    (nsmul_ne_zero_of_mem hp hX three_ne_zero (by norm_num))
  have e : tnfX ⟨X.tateNormalFormCoeffs, hc⟩ = C • X := by rw [hC]; rfl
  rw [e, ← smul_pdia, tateNormalFormCoeffs_smul]

/-- The conditions under which the diamond operator is defined: `p ≥ 4` prime and `p ∤ a`. -/
def DiaOK (p a : ℕ) : Prop := 4 ≤ p ∧ p.Prime ∧ ¬ p ∣ a

open Classical in
/-- **The diamond operator `⟨a⟩` on the `F`-points of `Y₁(p)`** (Tate normal forms of exact order `p`): the Tate
normal form of `(E, aP)`. Outside `DiaOK p a`, the identity. -/
noncomputable def tdia {p : ℕ} (a : ℕ) (c : tateNormalFormExactOrder F p) : tateNormalFormExactOrder F p :=
  if h : DiaOK p a then
    ⟨(pdia a (tnfX c)).tateNormalFormCoeffs,
      tateNormalFormCoeffs_mem_tateNormalFormExactOrder h.1 (pdia_mem h.2.1 h.2.2 (tnfX_mem c))⟩
  else c

theorem tdia_val {p a : ℕ} (h : DiaOK p a) (c : tateNormalFormExactOrder F p) :
    (tdia a c).1 = (pdia a (tnfX c)).tateNormalFormCoeffs := by
  rw [tdia, dite_cond_eq_true (eq_true h)]

theorem tdia_eq {p a : ℕ} (h : DiaOK p a) (c : tateNormalFormExactOrder F p) :
    tdia a c = ⟨(pdia a (tnfX c)).tateNormalFormCoeffs,
      tateNormalFormCoeffs_mem_tateNormalFormExactOrder h.1 (pdia_mem h.2.1 h.2.2 (tnfX_mem c))⟩ := by
  rw [tdia, dite_cond_eq_true (eq_true h)]

/-- **`⟨ab⟩ = ⟨a⟩⟨b⟩`.** -/
theorem tdia_mul {p a b : ℕ} (ha : DiaOK p a) (hb : DiaOK p b) (c : tateNormalFormExactOrder F p) :
    tdia (a * b) c = tdia a (tdia b c) := by
  have hab : DiaOK p (a * b) := ⟨ha.1, ha.2.1, fun h => (ha.2.1.dvd_mul.mp h).elim ha.2.2 hb.2.2⟩
  apply Subtype.ext
  rw [tdia_val hab, tdia_val ha, tdia_eq hb, tnf_pdia_tnfX ha.1 a (pdia_mem hb.2.1 hb.2.2 (tnfX_mem c)),
    pdia_pdia]

theorem pdia_of_mod_one {p a : ℕ} {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F p) (h : a % p = 1) :
    pdia a X = X := by
  obtain ⟨_, hN⟩ := (mem_exactOrder_iff X).mp hX
  unfold pdia
  rw [← mod_addOrderOf_nsmul, hN, h, one_smul]

/-- **`⟨a⟩ = id` for `a ≡ 1 (mod p)`.** -/
theorem tdia_of_mod_one {p a : ℕ} (_hp : 4 ≤ p) (h : a % p = 1) (c : tateNormalFormExactOrder F p) :
    tdia a c = c := by
  by_cases hok : DiaOK p a
  · apply Subtype.ext
    rw [tdia_val hok, pdia_of_mod_one (tnfX_mem c) h, tnf_tnfX]
  · simp only [tdia, hok, dite_false]

/-- The Tate normal form of `(E, -P)` is that of `(E, P)`. -/
theorem tnf_neg (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    (⟨W, -P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs = (⟨W, P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some, tateNormalFormCoeffs_mk_some, tateNormalFormCoeffs_mk_some]
    have hψ : ∀ y', W.ψ₂.evalEval x y' = 2 * y' + W.a₁ * x + W.a₃ := fun y' =>
      Affine.evalEval_polynomialY (W := W.toAffine) x y'
    rw [hψ, hψ]
    simp only [Affine.negY]
    set D := 2 * y + W.a₁ * x + W.a₃ with hD
    have e : 2 * (-y - W.a₁ * x - W.a₃) + W.a₁ * x + W.a₃ = -D := by rw [hD]; ring
    rw [e]
    by_cases h0 : D = 0
    · simp [h0]
    · refine Prod.ext ?_ ?_
      · simp only [inv_neg]
        field_simp
        ring
      · simp only [inv_neg, Even.neg_pow (by decide : Even 8)]

theorem pdia_of_mod_neg {p a : ℕ} (hp : 4 ≤ p) {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F p)
    (h : a % p = p - 1) : (pdia a X).tateNormalFormCoeffs = X.tateNormalFormCoeffs := by
  obtain ⟨_, hN⟩ := (mem_exactOrder_iff X).mp hX
  have hneg : a • X.point = -X.point := by
    rw [← mod_addOrderOf_nsmul, hN, h]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← hN, addOrderOf_nsmul_eq_zero]
  unfold pdia
  rw [hneg]
  exact tnf_neg X.curve X.point

/-- **`⟨a⟩ = id` for `a ≡ -1 (mod p)`** (`(E, -P) ≅ (E, P)`). -/
theorem tdia_of_mod_neg {p a : ℕ} (hp : 4 ≤ p) (h : a % p = p - 1) (c : tateNormalFormExactOrder F p) :
    tdia a c = c := by
  by_cases hok : DiaOK p a
  · apply Subtype.ext
    rw [tdia_val hok, pdia_of_mod_neg hp (tnfX_mem c) h, tnf_tnfX]
  · simp only [tdia, hok, dite_false]

end Field

section Map

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

/-- The map on points along a field homomorphism `φ : K →+* L` (mathlib's `Point.map` for the `K`-algebra `L`). -/
noncomputable def ptmap (φ : K →+* L) (W : WeierstrassCurve K) : W.toAffine.Point →+ (W.map φ).toAffine.Point :=
  letI : Algebra K L := φ.toAlgebra
  WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (S := K) (Algebra.ofId K L)

theorem ptmap_some (φ : K →+* L) (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h' : (W.map φ).toAffine.Nonsingular (φ x) (φ y), ptmap φ W (.some x y h) = .some (φ x) (φ y) h' :=
  ⟨_, rfl⟩

theorem ptmap_injective (φ : K →+* L) (W : WeierstrassCurve K) : Function.Injective (ptmap φ W) := by
  letI : Algebra K L := φ.toAlgebra
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) (S := K) (Algebra.ofId K L)

/-- A pointed curve over `K`, mapped to `L`. -/
noncomputable def mapX (φ : K →+* L) (X : PointedWeierstrassCurve K) : PointedWeierstrassCurve L :=
  ⟨X.curve.map φ, ptmap φ X.curve X.point⟩

theorem mapX_pdia (φ : K →+* L) (a : ℕ) (X : PointedWeierstrassCurve K) :
    mapX φ (pdia a X) = pdia a (mapX φ X) := by
  unfold mapX pdia
  simp only [map_nsmul]

/-- **The Tate normal form coefficients commute with field homomorphisms.** -/
theorem tnf_mapX (φ : K →+* L) (X : PointedWeierstrassCurve K) :
    (mapX φ X).tateNormalFormCoeffs = Prod.map φ φ X.tateNormalFormCoeffs := by
  obtain ⟨W, P⟩ := X
  cases P with
  | zero =>
    show (⟨W.map φ, ptmap φ W 0⟩ : PointedWeierstrassCurve L).tateNormalFormCoeffs =
      Prod.map φ φ (⟨W, 0⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs
    rw [map_zero, tateNormalFormCoeffs_mk_zero, tateNormalFormCoeffs_mk_zero]
    simp
  | some x y h =>
    obtain ⟨h', e⟩ := ptmap_some φ W h
    show (⟨W.map φ, ptmap φ W (.some x y h)⟩ : PointedWeierstrassCurve L).tateNormalFormCoeffs = _
    rw [e, tateNormalFormCoeffs_mk_some, tateNormalFormCoeffs_mk_some]
    simp only [WeierstrassCurve.map_Ψ₃, WeierstrassCurve.map_ψ₂, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      Polynomial.map_mapRingHom_evalEval, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄,
      Prod.map, map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat]

omit [DecidableEq L] in
theorem mk_some_congr {W W' : WeierstrassCurve L} (hW : W = W') {x y x' y' : L} (hx : x = x') (hy : y = y')
    (h : W.toAffine.Nonsingular x y) (h' : W'.toAffine.Nonsingular x' y') :
    (⟨W, .some x y h⟩ : PointedWeierstrassCurve L) = ⟨W', .some x' y' h'⟩ := by
  subst hW hx hy; rfl

theorem tnfX_map {p : ℕ} (φ : K →+* L) (c : tateNormalFormExactOrder K p)
    (c' : tateNormalFormExactOrder L p) (hc : c'.1 = Prod.map φ φ c.1) : tnfX c' = mapX φ (tnfX c) := by
  obtain ⟨h', e⟩ := ptmap_some φ (WeierstrassCurve.tateNormalForm c.1.1 c.1.2)
    (WeierstrassCurve.nonsingular_tateNormalForm_zero c.1.1 (mem_tateNormalFormExactOrder_iff.mp c.2).1)
  show PointedWeierstrassCurve.tateNormalForm c'.1.1 _ = ⟨(WeierstrassCurve.tateNormalForm c.1.1 c.1.2).map φ, ptmap φ _ (.some 0 0 _)⟩
  rw [e, tateNormalForm_def]
  refine mk_some_congr ?_ (map_zero φ).symm (map_zero φ).symm _ _
  rw [WeierstrassCurve.map_tateNormalForm, hc]
  rfl

/-- **The diamond operator commutes with field homomorphisms**: if `c'` is the image of `c` under `φ`, then
`⟨a⟩ c'` is the image of `⟨a⟩ c`. -/
theorem tdia_map {p a : ℕ} (φ : K →+* L) (c : tateNormalFormExactOrder K p)
    (c' : tateNormalFormExactOrder L p) (hc : c'.1 = Prod.map φ φ c.1) :
    (tdia a c').1 = Prod.map φ φ (tdia a c).1 := by
  by_cases hok : DiaOK p a
  · rw [tdia_val hok, tdia_val hok, tnfX_map φ c c' hc, ← mapX_pdia, tnf_mapX]
  · simp only [tdia, hok, dite_false, hc]

end Map

end Paper57.Stage4.Geom
