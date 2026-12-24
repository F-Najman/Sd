import Paper57.Stage3.Lemmas.Closed
import Paper57.Stage3.Lemmas.Y73
import Paper57.Stage3.Narrow.WeilY89

/-!
# Paper 57, Stage 3, track D: consistency witnesses (toy instances)

Scope of this test: no model
instance witnesses the consistency of the (M) surfaces. Toy instances (`toyClosedInputs` and `toyWeil_valid` genuine, `toyY73Inputs` degenerate), built in
Lean from concrete data, showing that the fields of an input structure are jointly satisfiable (so the
theorems proved from them are not vacuous for that structure in isolation):

* `toyClosedInputs : ClosedInputs toyX toyP (fun _ => 1)` (track B's `lem:closed` inputs): the curve
  `ℙ¹` over `ℚ` seen through its two points `0, ∞` and the monomials `t^n` (`n ∈ ℤ`), with
  `ord_0 t^n = n`, `ord_∞ t^n = -n`, `Pic = ℤ` (the degree) and gonality `1`. Functions are non-constant,
  orders and poles are non-trivial, and `lin_equiv` holds because a degree-0 divisor supported on
  `{0, ∞}` is principal.
* `toyWeil_valid : toyWeil.Valid toyFix` (track D's Weil-pairing inputs of `lem:Y89`, `WeilPt.Valid`):
  `E[89] = (ℤ/89)²`, `E' = ℤ/89` (only `φ(E[89]) = ⟨Q⟩` is modelled), `P = (1, 0)`, `T = (0, 1)`, `φ` the second coordinate (`ker φ = ⟨P⟩`), the Weil
  pairing `e(S, S') = ζ^{det(S, S')}` for a primitive `89`-th root of unity `ζ ∈ ℚ̄`, and for every
  `σ` with `σ(ζ) = ζ^u`, `u ∈ U` (`toyFix`), `Ψ σ = diag(u, 1)`, `Ψ' σ = χ σ = id`, automorphisms `±1`.
  So `WeilPt.Valid.gal` has a model with a non-trivial set of `σ`.
* `toyY73Inputs : Y73Inputs toyQ2` (track B's `lem:Y73` inputs, the largest (M) surface of track B,
  review should-fix 6): `Y` with one closed point, a rational cusp (`X₁(73)`, `X₀(73)` likewise); `J_Y`
  with `Pic = ℤ`; `Y_{𝔽₃}` with a rational cusp and a supersingular closed point of degree `2` whose
  two geometric points are swapped by `Φ` and fixed by `s`, so `Φ² = s` there; `gon = 5`. All `29`
  fields hold; the (O)/(E) fields `finite`, `red_inj`, `mazur73`, `ss_frob`, `gon_bound` are
  non-vacuous here, those about ordinary points and non-rational cusps are vacuous.

These are consistency checks of single structures, not models of the whole endpoint.
-/

namespace Paper57.Stage3.Narrow.Sanity

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Lemmas.Closed
  Paper57.Stage3.Lemmas.Y89 Paper57.Stage3.Narrow.WeilY89

/-! ## A toy instance of `ClosedInputs` -/

/-- `ℙ¹` through its two points `0` (`false`) and `∞` (`true`), each of degree `1`. -/
abbrev toyX : X1Model where
  Cl _ := Bool
  deg _ := 1
  IsCusp _ := False
  dia _ x := x
  pt _ := false

/-- `Pic = ℤ`, the class of a point is `1`. -/
abbrev toyP : X1Pic toyX where
  Pic _ := ℤ
  cls _ := 1
  pdeg _ := AddMonoidHom.id ℤ
  T2 x := {x, x, x}
  T2P _ := AddMonoidHom.id ℤ
  diaP _ _ := AddMonoidHom.id ℤ
  c0 _ := false

/-- `ord_x t^n` for `x ∈ {0, ∞}` -/
def toyOrd (n : ℤ) (x : Bool) : ℤ := if x = false then n else -n

/-- the polar divisor of `t^n` -/
def toyPole (n : ℤ) : Multiset Bool :=
  if 0 ≤ n then Multiset.replicate n.toNat true else Multiset.replicate (-n).toNat false

/-- The monomials `t^n`: `ord_0 = n`, `ord_∞ = -n`. -/
abbrev toyD : ClosedData toyX where
  Fn _ := ℤ
  ord n x := toyOrd n x
  pole n := toyPole n
  fdeg n := Int.natAbs n
  IsConst n := n = (0 : ℤ)

theorem card_bool (D : Multiset Bool) : Multiset.card D = D.count false + D.count true := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons b D ih => cases b <;> simp [ih] <;> omega

/-- `pole_count` for the toy curve (for any decidability instance). -/
theorem toy_count {inst : DecidableEq Bool} (n : ℤ) (x : Bool) :
    @Multiset.count Bool inst x (toyPole n) = (-(toyOrd n x)).toNat := by
  obtain rfl : inst = instDecidableEqBool := Subsingleton.elim _ _
  unfold toyPole toyOrd
  rcases x with _ | _
  · have e : (if false = false then n else -n) = n := rfl
    rw [e]
    by_cases h : 0 ≤ n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Multiset.count_replicate,
        ite_eq_right_of_eq_false _ _ (eq_false (by decide)), Int.toNat_of_nonpos (by omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Multiset.count_replicate_self]
  · have e : (if true = false then n else -n) = -n := rfl
    rw [e, neg_neg]
    by_cases h : 0 ≤ n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Multiset.count_replicate_self]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Multiset.count_replicate,
        ite_eq_right_of_eq_false _ _ (eq_false (by decide)), Int.toNat_of_nonpos (by omega)]

/-- `lin_equiv` for the toy curve (for any decidability instance). -/
theorem toy_lin {inst : DecidableEq Bool} (D₁ D₂ : Multiset Bool)
    (hc : Multiset.card D₁ = Multiset.card D₂) (x : Bool) :
    toyOrd (((@Multiset.count Bool inst false D₁ : ℕ) : ℤ) - ((@Multiset.count Bool inst false D₂ : ℕ) : ℤ)) x =
      ((@Multiset.count Bool inst x D₁ : ℕ) : ℤ) - ((@Multiset.count Bool inst x D₂ : ℕ) : ℤ) := by
  obtain rfl : inst = instDecidableEqBool := Subsingleton.elim _ _
  rw [card_bool, card_bool] at hc
  unfold toyOrd
  rcases x with _ | _
  · rfl
  · have e : ∀ m : ℤ, (if true = false then m else -m) = -m := fun _ => rfl
    rw [e]
    omega

theorem toy_link (p : ℕ) : (toyD.curve p).Link 1 where
  ord_const n hn x := by
    change n = (0 : ℤ) at hn
    change toyOrd n x = 0
    subst hn; simp [toyOrd]
  pole_count n x := toy_count (n : ℤ) x
  fdeg_pole n _ := by
    change Int.natAbs (n : ℤ) = ((toyPole n).map (fun _ => 1)).sum
    unfold toyPole
    split_ifs with h
    · simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
    · simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
  gon_le n hn := by
    change ¬ (n : ℤ) = 0 at hn
    change 1 ≤ Int.natAbs (n : ℤ)
    exact Int.natAbs_pos.mpr hn

/-- **`ClosedInputs` is satisfiable** (non-degenerately). -/
def toyClosedInputs : ClosedInputs toyX toyP (fun _ => 1) where
  D := toyD
  link := fun {p} _ _ => toy_link p
  lin_equiv := fun {p} _ _ D₁ D₂ h => by
    have hc : Multiset.card D₁ = Multiset.card D₂ := by
      have h' : (D₁.map fun _ => (1 : ℤ)).sum = (D₂.map fun _ => (1 : ℤ)).sum := h
      simpa using h'
    exact ⟨_, fun x => toy_lin D₁ D₂ hc x⟩

/-! ## A toy instance of `WeilPt.Valid` -/

instance : NeZero ((89 : ℕ) : Qbar) := ⟨by exact_mod_cast (by norm_num : (89 : ℕ) ≠ 0)⟩

/-- a primitive `89`-th root of unity in `ℚ̄` -/
noncomputable def zeta : Qbar := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 89).choose

theorem zeta_prim : IsPrimitiveRoot zeta 89 :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 89).choose_spec

/-- the `σ` acting on `ζ` by an element of `U` (the `σ` fixing `ℚ(ζ₈₉)^U`) -/
def toyFix (σ : Qbar ≃ₐ[ℚ] Qbar) : Prop := ∃ u ∈ U89, σ zeta = zeta ^ (u : ZMod 89).val

open Classical in
/-- the element `u ∈ U` of a `σ` in `toyFix` (junk `1` otherwise) -/
noncomputable def uOf (σ : Qbar ≃ₐ[ℚ] Qbar) : (ZMod 89)ˣ :=
  if h : toyFix σ then h.choose else 1

theorem uOf_spec {σ : Qbar ≃ₐ[ℚ] Qbar} (h : toyFix σ) :
    uOf σ ∈ U89 ∧ σ zeta = zeta ^ ((uOf σ : (ZMod 89)ˣ) : ZMod 89).val := by
  rw [uOf, dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec

/-- `det(S, S') = S₁S'₂ - S₂S'₁` -/
def det2 (S S' : ZMod 89 × ZMod 89) : ZMod 89 := S.1 * S'.2 - S.2 * S'.1

/-- `diag(u, 1)` -/
def scale (u : (ZMod 89)ˣ) : (ZMod 89 × ZMod 89) ≃+ (ZMod 89 × ZMod 89) where
  toFun S := ((u : ZMod 89) * S.1, S.2)
  invFun S := (((u⁻¹ : (ZMod 89)ˣ) : ZMod 89) * S.1, S.2)
  left_inv S := by
    ext
    · change ((u⁻¹ : (ZMod 89)ˣ) : ZMod 89) * ((u : ZMod 89) * S.1) = S.1
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rfl
  right_inv S := by
    ext
    · change (u : ZMod 89) * (((u⁻¹ : (ZMod 89)ˣ) : ZMod 89) * S.1) = S.1
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    · rfl
  map_add' S S' := by
    ext
    · change (u : ZMod 89) * (S.1 + S'.1) = (u : ZMod 89) * S.1 + (u : ZMod 89) * S'.1
      ring
    · rfl

theorem scale_apply (u : (ZMod 89)ˣ) (S : ZMod 89 × ZMod 89) :
    scale u S = ((u : ZMod 89) * S.1, S.2) := rfl

/-- The toy data. -/
noncomputable abbrev toyWeil : WeilPt where
  E := ZMod 89 × ZMod 89
  E' := ZMod 89
  phi := LinearMap.snd (ZMod 89) (ZMod 89) (ZMod 89)
  P := (1, 0)
  T := (0, 1)
  Q := 1
  e S S' := zeta ^ (det2 S S').val
  Psi σ := scale (uOf σ)
  Psi' _ := AddEquiv.refl _
  chi _ := AddEquiv.refl _
  IsAut α := α = AddEquiv.refl _ ∨ α = AddEquiv.neg _

theorem zeta_pow_add (a b : ZMod 89) : zeta ^ (a + b).val = zeta ^ a.val * zeta ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 89, pow_add, pow_mul, zeta_prim.pow_eq_one,
    one_pow, mul_one]

/-- **`WeilPt.Valid` is satisfiable** (for the non-trivial set `toyFix` of `σ`). -/
theorem toyWeil_valid : toyWeil.Valid toyFix where
  P_ne := by
    intro h
    have := congrArg Prod.fst h
    change (1 : ZMod 89) = 0 at this
    exact absurd this (by decide)
  Q_ne := by change (1 : ZMod 89) ≠ 0; decide
  phiP := rfl
  phiT := rfl
  fin_E := by change FiniteDimensional (ZMod 89) (ZMod 89 × ZMod 89); infer_instance
  finrank_E := by
    change Module.finrank (ZMod 89) (ZMod 89 × ZMod 89) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  psiP := fun σ h => ⟨uOf σ, (uOf_spec h).1, by
    change scale (uOf σ) (1, 0) = ((uOf σ : (ZMod 89)ˣ) : ZMod 89) • ((1 : ZMod 89), (0 : ZMod 89))
    rw [scale_apply]; ext <;> simp⟩
  psiQ := fun _ _ => ⟨1, U89.one_mem, by
    change (1 : ZMod 89) = ((1 : (ZMod 89)ˣ) : ZMod 89) • (1 : ZMod 89); simp⟩
  chi_phi := fun σ _ S => by
    change S.2 = (scale (uOf σ) S).2
    rw [scale_apply]
  chi_aut := fun _ _ => ⟨AddEquiv.refl _, Or.inl rfl, fun _ _ => rfl, fun _ => rfl⟩
  cm_fix := by
    intro α hα c hc
    rcases hα with rfl | rfl
    · left
      change (1 : ZMod 89) = c • (1 : ZMod 89) at hc
      rw [smul_eq_mul, mul_one] at hc
      exact hc.symm
    · right
      change -(1 : ZMod 89) = c • (1 : ZMod 89) at hc
      rw [smul_eq_mul, mul_one] at hc
      exact hc.symm
  e_mu := fun S S' => by
    change (zeta ^ (det2 S S').val) ^ 89 = 1
    rw [← pow_mul, mul_comm, pow_mul, zeta_prim.pow_eq_one, one_pow]
  e_add_left := fun S₁ S₂ S' => by
    change zeta ^ (det2 (S₁ + S₂) S').val = zeta ^ (det2 S₁ S').val * zeta ^ (det2 S₂ S').val
    rw [← zeta_pow_add]; congr 2; simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  e_add_right := fun S S₁ S₂ => by
    change zeta ^ (det2 S (S₁ + S₂)).val = zeta ^ (det2 S S₁).val * zeta ^ (det2 S S₂).val
    rw [← zeta_pow_add]; congr 2; simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  e_alt := fun S => by
    change zeta ^ (det2 S S).val = 1
    simp [det2, mul_comm]
  e_nondeg := fun S h => by
    have hz : ∀ S' : ZMod 89 × ZMod 89, det2 S S' = 0 := by
      intro S'
      have h1 : zeta ^ (det2 S S').val = 1 := h S'
      rw [zeta_prim.pow_eq_one_iff_dvd] at h1
      rw [← ZMod.val_eq_zero]
      have := ZMod.val_lt (det2 S S')
      omega
    have h0 := hz (0, 1)
    have h1 := hz (1, 0)
    simp only [det2, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h0 h1
    exact Prod.ext h0 h1
  e_gal := fun σ h S S' => by
    obtain ⟨_, hσ⟩ := uOf_spec h
    change zeta ^ (det2 (scale (uOf σ) S) (scale (uOf σ) S')).val = σ (zeta ^ (det2 S S').val)
    rw [map_pow, hσ, ← pow_mul, ← WeilPt.pow_val_mul zeta_prim.pow_eq_one]
    congr 2
    simp only [det2, scale_apply]; ring

/-! ## A toy instance of `Y73Inputs` -/

section Y73Toy

open Paper57.Stage2.Sieve Paper57.Stage3.Lemmas Paper57.Stage3.Lemmas.Y73

/-- one closed point, a rational cusp, with one geometric point -/
abbrev cuspCurve : GCurve Unit := ⟨Unit, fun _ => 1, fun _ => True, Unit, fun _ => (), fun _ y => y⟩

/-- `X₁(p)` with one closed point, a rational cusp -/
abbrev toyX1 : X1Model where
  Cl _ := Unit
  deg _ := 1
  IsCusp _ := True
  dia _ x := x
  pt _ := ()

/-- its geometric points -/
abbrev toyG : X1Geom toyX1 where
  Γ := Unit
  Pt _ := Unit
  cl _ := ()
  gal _ y := y
  gdia _ y := y
  autOrd _ := 2
  CMIn _ := False

/-- `X₀(p)`, `Y = X_H` (both `cuspCurve`) and the maps -/
abbrev toyQ2 : X1Quot toyG where
  X0 _ := cuspCurve
  pi0 _ := ⟨fun _ => (), fun _ => ()⟩
  XH _ := cuspCurve
  piH _ _ := ()
  piHg _ _ := ()
  gH _ := 2
  rhoH _ := ⟨fun _ => (), fun _ => ()⟩

/-- junk `FrobPt` (only used at ordinary points, of which there are none) -/
abbrev toyFrobPt : FrobPt := ⟨Unit, 0, 0, 0, 0⟩

/-- `Φ` on the three geometric points of `Y_{𝔽₃}`: the cusp `0` is fixed, `1 ↔ 2` -/
def frob3 (g : Fin 3) : Fin 3 := if g = 1 then 2 else if g = 2 then 1 else 0

/-- the toy data -/
abbrev toyY73Data : Y73Data toyQ2 where
  s y := y
  sg y := y
  Pic := ℤ
  cls _ := 1
  pdeg := AddMonoidHom.id ℤ
  sP := AddMonoidHom.id ℤ
  gon := 5
  Pt3 := Bool
  deg3 b := if b then 2 else 1
  kind3 b := if b then FKind.supersingular else FKind.ratCusp
  s3 b := b
  red3 _ := {false}
  Pic3 := ℤ
  cls3 b := if b then 2 else 1
  redP := AddMonoidHom.id ℤ
  Geo3 := Fin 3
  cl3 g := decide (g ≠ 0)
  frob := frob3
  sg3 g := g
  fd _ := toyFrobPt
  Fn := Unit
  ord _ _ := 0
  pole _ := 0
  fdeg _ := 0
  IsConst _ := True

theorem unit_lin {inst : DecidableEq Unit} (D₁ D₂ : Multiset Unit)
    (h : Multiset.card D₁ = Multiset.card D₂) (x : Unit) :
    (0 : ℤ) = ((@Multiset.count Unit inst x D₁ : ℕ) : ℤ) - ((@Multiset.count Unit inst x D₂ : ℕ) : ℤ) := by
  obtain rfl : inst = instDecidableEqPUnit := Subsingleton.elim _ _
  rw [Multiset.count_eq_card.mpr (fun _ _ => rfl), Multiset.count_eq_card.mpr (fun _ _ => rfl), h,
    sub_self]

theorem unit_count {inst : DecidableEq Unit} (x : Unit) :
    @Multiset.count Unit inst x 0 = (-(0 : ℤ)).toNat := by simp

/-- **`Y73Inputs` is satisfiable** (by a degenerate inhabitant: `s = id`, one cusp, constant functions;
Stage 3 review of track D, should-fix 7). -/
def toyY73Inputs : Y73Inputs toyQ2 where
  D := toyY73Data
  s_cl _ := rfl
  s_piH _ := rfl
  piHg_surj _ := ⟨(), rfl⟩
  rho_pi _ := rfl
  piH_cusp _ _ := trivial
  s_cusp _ h := h
  s_deg _ := rfl
  s_inv _ := rfl
  pdeg_cls _ := rfl
  cls_s _ := rfl
  finite := by
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    rintro _ ⟨c, _, rfl⟩
    change c - c = 0
    exact sub_self c
  red_inj c hc _ _ := hc
  fn_link := {
    ord_const := fun _ _ _ => rfl
    pole_count := fun _ x => unit_count x
    fdeg_pole := fun _ h => absurd trivial h
    gon_le := fun _ h => absurd trivial h }
  lin_equiv D₁ D₂ h := by
    have hc : Multiset.card D₁ = Multiset.card D₂ := by
      have h' : (D₁.map fun _ => (1 : ℤ)).sum = (D₂.map fun _ => (1 : ℤ)).sum := h
      simpa using h'
    exact ⟨(), fun x => unit_lin D₁ D₂ hc x⟩
  gon_bound := by norm_num
  mazur73 := fun ⟨_, _, h⟩ => h trivial
  deg3_pos b := by cases b <;> decide
  red_deg _ := rfl
  red_s _ := rfl
  redP_cls _ := rfl
  lift_rat z hz := by
    cases z
    · exact ⟨(), trivial, rfl, rfl⟩
    · exact absurd hz (by decide)
  cl3_surj z := by
    cases z
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  cl3_frob g := by fin_cases g <;> rfl
  frob_deg g := by fin_cases g <;> rfl
  s3_cl _ := rfl
  fd_valid z hz := by cases z <;> exact absurd hz (by decide)
  ord_tr z hz := by cases z <;> exact absurd hz (by decide)
  ss_frob g _ := by fin_cases g <;> rfl
  cusp_frob g hg := by fin_cases g <;> exact absurd hg (by decide)

end Y73Toy

end Paper57.Stage3.Narrow.Sanity
