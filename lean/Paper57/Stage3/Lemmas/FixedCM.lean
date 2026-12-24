import Paper57.Stage2.Global.Geom

/-!
# Paper 57, Stage 3, track B: the automorphism step of `lem:CM` (`fixed_cm`)

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, proof of `lem:CM`:

> As `X₁(p)` is a fine moduli space, we can take `E` and `P` to be defined over `F = ℚ(x)`. If
> `⟨a⟩ ≠ 1` fixes `x`, there is an automorphism `α ≠ ±1` of `E` with `α(P) = aP`. It is unique, as an
> automorphism `β ≠ 1` fixes no point of order `p` (`β - 1` has degree at most `4`), so `α` is
> defined over `F`. Hence `j(E) ∈ {0, 1728}`, and `α` acts on the invariant differential by a root
> of unity `ζ ∈ F` of order `3`, `4` or `6`, so the field `k = ℚ(ζ)` of complex multiplication of
> `E` is contained in `F` […] `μ = #Aut(E)` is `4` if `j(E) = 1728` and `6` if `j(E) = 0`.

This module proves the Stage 2 field `X1GeomLink.fixed_cm` (`Stage2/Global/Geom.lean`, (O)) from
`CMInputs G` (theorem `fixed_cm_of`). The data are, for each geometric point `y = (E, P)` of
`X₁(p)`: the group `Aut(E)` (over `ℚ̄`) acting on the group `E(ℚ̄)`, the point `P`, the automorphism
`-1`, and the Galois group `Gal(ℚ̄/F)`, `F = ℚ(x)`, acting on `Aut(E)` and on `E(ℚ̄)`. Proved here
(the paper's argument): `α ≠ ±1` (as `b ≢ ±1 mod p` and `P` has order `p`), the uniqueness of `α`
(from the (E) fact that `β ≠ 1` fixes only points killed by some `n ≤ 4 < p`), and the descent
(`σ(α)` also maps `P` to `bP`, so `σ(α) = α` for every `σ ∈ Gal(ℚ̄/F)`). The remaining inputs are
(M) the moduli interpretation and the compatibility of the Galois action, and (E) the
classification of automorphism groups of elliptic curves in characteristic `0`.
-/

namespace Paper57.Stage3.Lemmas.FixedCM

open Paper57.Stage2 Paper57.Stage2.Global

/-- For each geometric point `y = (E, P)` of `X₁(p)` (junk at the cusps): `Aut(E)` over `ℚ̄`, its
action on `E(ℚ̄)`, the point `P`, the automorphism `-1`, and `Gal(ℚ̄/F)` (`F = ℚ(x)`, `x` the closed
point below `y`) acting on `Aut(E)` (`α ↦ σ ∘ α ∘ σ⁻¹`) and on `E(ℚ̄)`. -/
structure CMData {X : X1Model} (G : X1Geom X) : Type 1 where
  /-- `Aut(E)` -/
  Aut : {p : ℕ} → G.Pt p → Type
  [autGrp : ∀ {p : ℕ} (y : G.Pt p), Group (Aut y)]
  [autFin : ∀ {p : ℕ} (y : G.Pt p), Fintype (Aut y)]
  /-- `E(ℚ̄)` -/
  EP : {p : ℕ} → G.Pt p → Type
  [epGrp : ∀ {p : ℕ} (y : G.Pt p), AddCommGroup (EP y)]
  /-- the point `P` -/
  pt : {p : ℕ} → (y : G.Pt p) → EP y
  /-- the action of `Aut(E)` on `E(ℚ̄)` -/
  act : {p : ℕ} → (y : G.Pt p) → Aut y → EP y →+ EP y
  /-- the automorphism `-1` -/
  neg1 : {p : ℕ} → (y : G.Pt p) → Aut y
  /-- `Gal(ℚ̄/F)`, `F = ℚ(x)` -/
  GalF : {p : ℕ} → G.Pt p → Type
  /-- `σ(α) = σ ∘ α ∘ σ⁻¹` -/
  galA : {p : ℕ} → (y : G.Pt p) → GalF y → Aut y → Aut y
  /-- `σ` on `E(ℚ̄)` -/
  galP : {p : ℕ} → (y : G.Pt p) → GalF y → EP y →+ EP y

attribute [instance] CMData.autGrp CMData.autFin CMData.epGrp

/-- The narrower inputs of the automorphism step of `lem:CM`, for primes `p ≥ 5` and non-cuspidal
geometric points. Categories: (E) external theorem, (M) model comparison. -/
structure CMInputs {X : X1Model} (G : X1Geom X) : Type 1 where
  /-- the data -/
  D : CMData G
  /-- (M) moduli interpretation: `⟨b⟩ (E, P) = (E, bP)`, so if `⟨b⟩` fixes `y = (E, P)` there is
  an isomorphism `α : E → E` with `α(P) = bP` -/
  moduli : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (b : ℕ) (y : G.Pt p), ¬ p ∣ b →
    ¬ X.IsCusp (G.cl y) → G.gdia b y = y → ∃ α, D.act y α (D.pt y) = b • D.pt y
  /-- (M) `P` has order `p` -/
  pt_order : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : G.Pt p, ¬ X.IsCusp (G.cl y) →
    addOrderOf (D.pt y) = p
  /-- (M) `Aut(E)` acts on `E(ℚ̄)` (`act` is a group action) -/
  act_one : ∀ {p : ℕ} (y : G.Pt p) (Q : D.EP y), D.act y 1 Q = Q
  /-- (M) `(αβ)(Q) = α(β(Q))` -/
  act_mul : ∀ {p : ℕ} (y : G.Pt p) (α β : D.Aut y) (Q : D.EP y),
    D.act y (α * β) Q = D.act y α (D.act y β Q)
  /-- (M) `-1` acts as `-1` -/
  act_neg1 : ∀ {p : ℕ} (y : G.Pt p) (Q : D.EP y), D.act y (D.neg1 y) Q = -Q
  /-- (E) for an automorphism `β ≠ 1` of `E`, `β - 1` is a non-zero isogeny of degree
  `|1 - ζ|² ≤ 4` (`ζ` a root of unity of order `2`, `3`, `4` or `6`; `[Silverman, Theorem III.10.1,
  Theorem III.6.2 a) and Corollary III.6.3]`), so every point fixed by `β` is killed by some `n ≤ 4` -/
  fix_small : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) → ∀ β : D.Aut y, β ≠ 1 →
    ∀ Q : D.EP y, D.act y β Q = Q →
    ∃ n : ℕ, 0 < n ∧ n ≤ 4 ∧ n • Q = 0
  /-- (M) `E` and `P` are defined over `F = ℚ(x)` (`X₁(p)` is a fine moduli space): `σ(P) = P` -/
  galP_pt : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (y : G.Pt p), ¬ X.IsCusp (G.cl y) →
    ∀ σ : D.GalF y, D.galP y σ (D.pt y) = D.pt y
  /-- (M) `σ(α(Q)) = σ(α)(σ(Q))` -/
  galP_act : ∀ {p : ℕ} (y : G.Pt p) (σ : D.GalF y) (α : D.Aut y) (Q : D.EP y),
    D.galP y σ (D.act y α Q) = D.act y (D.galA y σ α) (D.galP y σ Q)
  /-- (M) `autOrd y = #𝒪^× = #Aut(E)` -/
  autOrd_card : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) → G.autOrd y = Fintype.card (D.Aut y)
  /-- (E) `#Aut(E) ∈ {2, 4, 6}` in characteristic `0` (`[Silverman, Theorem III.10.1]`) -/
  card_le : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) → Fintype.card (D.Aut y) ≤ 6
  /-- (E/O: the last step of the paper's proof of `lem:CM`, resting on `[Silverman, Theorem III.10.1
  and Corollary III.5.6]`) if `E/F` has an automorphism `α ≠ ±1` defined over `F` (fixed by
  `Gal(ℚ̄/F)`), then `j(E) ∈ {0, 1728}` and `α` acts on the invariant differential of `E/F` by a root
  of unity `ζ ∈ F` of order `3`, `4` or `6`, so the CM field `ℚ(ζ)` is contained in `F`: `CMIn y` -/
  cm_field : ∀ {p : ℕ} (y : G.Pt p), ¬ X.IsCusp (G.cl y) →
    (∃ α : D.Aut y, α ≠ 1 ∧ α ≠ D.neg1 y ∧ ∀ σ, D.galA y σ α = α) → G.CMIn y

section

variable {X : X1Model} {G : X1Geom X} (I : CMInputs G)

/-- A point of order `p ≥ 5` is fixed by no automorphism `β ≠ 1`. -/
theorem fix_pt {p : ℕ} (h5 : 5 ≤ p) (y : G.Pt p) (hnc : ¬ X.IsCusp (G.cl y)) (hord : addOrderOf (I.D.pt y) = p)
    (β : I.D.Aut y) (hfix : I.D.act y β (I.D.pt y) = I.D.pt y) : β = 1 := by
  by_contra hβ
  obtain ⟨n, hn0, hn4, hn⟩ := I.fix_small y hnc β hβ _ hfix
  have := Nat.le_of_dvd hn0 (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hn)
  omega

/-- The automorphism `α` with `α(P) = bP` is unique. -/
theorem unique_aut {p : ℕ} (h5 : 5 ≤ p) (y : G.Pt p) (hnc : ¬ X.IsCusp (G.cl y)) (hord : addOrderOf (I.D.pt y) = p) (b : ℕ)
    (α α' : I.D.Aut y) (hα : I.D.act y α (I.D.pt y) = b • I.D.pt y)
    (hα' : I.D.act y α' (I.D.pt y) = b • I.D.pt y) : α = α' := by
  have hinv : I.D.act y α'⁻¹ (b • I.D.pt y) = I.D.pt y := by
    rw [← hα', ← I.act_mul, inv_mul_cancel, I.act_one]
  have hβ : I.D.act y (α'⁻¹ * α) (I.D.pt y) = I.D.pt y := by
    rw [I.act_mul, hα, hinv]
  have := fix_pt I h5 y hnc hord _ hβ
  rw [inv_mul_eq_one] at this
  exact this.symm

end

/-- **The Stage 2 field `X1GeomLink.fixed_cm`** (the automorphism step of `lem:CM`): if `⟨b⟩ ≠ ⟨±1⟩`
fixes a non-cuspidal geometric point `y` of `X₁(p)`, then the CM field of its curve lies in `ℚ(x)`
(`CMIn y`) and `#𝒪^× ≤ 6`. -/
theorem fixed_cm_of {X : X1Model} {G : X1Geom X} (I : CMInputs G) :
    ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (b : ℕ) (y : G.Pt p), ¬ p ∣ b →
      ¬ (b % p = 1 ∨ b % p = p - 1) → ¬ X.IsCusp (G.cl y) → G.gdia b y = y →
        G.CMIn y ∧ G.autOrd y ≤ 6 := by
  intro p hp h5 b y hb hb1 hnc hfix
  refine ⟨?_, by rw [I.autOrd_card y hnc]; exact I.card_le y hnc⟩
  obtain ⟨α, hα⟩ := I.moduli hp h5 b y hb hnc hfix
  have hord := I.pt_order hp h5 y hnc
  have hb0 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · exact absurd (dvd_zero p) hb
    · exact h
  refine I.cm_field y hnc ⟨α, ?_, ?_, ?_⟩
  · -- `α ≠ 1`: otherwise `(b - 1) P = 0`, so `b ≡ 1`
    rintro rfl
    rw [I.act_one] at hα
    have h0 : (b - 1) • I.D.pt y = 0 := by
      have : b • I.D.pt y = (b - 1) • I.D.pt y + I.D.pt y := by
        rw [← succ_nsmul, Nat.sub_add_cancel hb0]
      rw [this] at hα
      exact (add_eq_right.mp hα.symm)
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hord] at hd
    apply hb1; left
    obtain ⟨c, hc⟩ := hd
    have : b = p * c + 1 := by omega
    rw [this, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · -- `α ≠ -1`: otherwise `(b + 1) P = 0`, so `b ≡ -1`
    rintro rfl
    rw [I.act_neg1] at hα
    have h0 : (b + 1) • I.D.pt y = 0 := by
      rw [succ_nsmul, ← hα, neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hord] at hd
    apply hb1; right
    obtain ⟨c, hc⟩ := hd
    have := Nat.mod_add_div b p
    have hlt := Nat.mod_lt b (show 0 < p by omega)
    -- `b + 1 = p c`, so `b % p = p - 1`
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · omega
      · exact h
    have : b = p * (c - 1) + (p - 1) := by
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, mul_one] at hc
      omega
    rw [this, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · -- descent: `σ(α)` also maps `P` to `bP`
    intro σ
    have hσ : I.D.act y (I.D.galA y σ α) (I.D.pt y) = b • I.D.pt y := by
      have := I.galP_act y σ α (I.D.pt y)
      rw [I.galP_pt hp h5 y hnc, hα, map_nsmul, I.galP_pt hp h5 y hnc] at this
      exact this.symm
    exact unique_aut I h5 y hnc hord b _ _ hσ hα

/-- C's `X1GeomLink` with the (O) field `fixed_cm` replaced by the narrower inputs `CMInputs`
(all the other fields as in `Stage2/Global/Geom.lean`). -/
structure X1GeomLinkB {X : X1Model} (G : X1Geom X) : Type 1 where
  /-- (M) closed points of `X₁(p)` are the Galois orbits of geometric points -/
  curve_valid : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (G.curve p).Valid
  /-- (M) `⟨a⟩` on geometric points lies over `⟨a⟩` on closed points -/
  cl_gdia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : G.Pt p), ¬ p ∣ a →
    G.cl (G.gdia a y) = X.dia a (G.cl y)
  /-- (M) `⟨ab⟩ = ⟨a⟩⟨b⟩` -/
  gdia_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (y : G.Pt p), ¬ p ∣ a → ¬ p ∣ b →
    G.gdia (a * b) y = G.gdia a (G.gdia b y)
  /-- (M) `⟨±1⟩` is the identity -/
  gdia_pm1 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : G.Pt p),
    (a % p = 1 ∨ a % p = p - 1) → G.gdia a y = y
  /-- the narrower inputs of the automorphism step of `lem:CM` ((M) and (E), see `CMInputs`) -/
  cm : CMInputs G
  /-- (E) Silverberg's bound `lem:silverberg` (`[PY, Section 1]`, `[BC, Theorem 1.1]`), as in
  `X1GeomLink.silverberg` -/
  silverberg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (y : G.Pt p), ¬ X.IsCusp (G.cl y) → G.CMIn y →
    2 * (p - 1) ≤ G.autOrd y * X.deg (G.cl y)

/-- `X1GeomLink G` from `X1GeomLinkB G` (`fixed_cm` by `fixed_cm_of`). -/
theorem X1GeomLinkB.toLink {X : X1Model} {G : X1Geom X} (L : X1GeomLinkB G) : X1GeomLink G :=
  ⟨L.curve_valid, L.cl_gdia, L.gdia_mul, L.gdia_pm1, fixed_cm_of L.cm, L.silverberg⟩

end Paper57.Stage3.Lemmas.FixedCM
