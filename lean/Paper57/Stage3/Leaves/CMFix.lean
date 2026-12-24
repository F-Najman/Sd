import Paper57.Stage3.Narrow.WeilY89

/-!
# Paper 57, Stage 3, track F: `lem:CM` in the Weil-pairing step of `lem:Y89` (`WeilPt.Valid.cm_fix`)

Manuscript `Overleaf manuscript` (d0a14d8), `sections/06_exceptions.tex`, proof of `lem:Y89`:

> The points `(E, P)`, `P ∈ 𝒫`, of `X₁(89)` above `y` have degree at most `22 < (89-1)/3`, so by
> `lem:CM` they are not fixed by non-trivial elements of `Δ(89)`. […] In the same way, using `y^τ`,
> the only automorphisms of `E/C` that preserve `φ(E[89])` are `±1`.

Track D assumed the consequence used in the Weil step as the (E/O) field `WeilPt.Valid.cm_fix`
(`Stage3/Narrow/WeilY89.lean`): an automorphism `α` of `E/C` with `α(Q) = cQ` has `c = ±1`. This
module proves exactly that field type (theorem `cm_fix_of`) from `Q ≠ 0` (the field `WeilPt.Valid.Q_ne`) and

* the core's `X1GeomLink.cm_bound` (`lem:CM`, proved in Stage 2 from Silverberg (E) and `fixed_cm`,
  which track B proves from `CMInputs` (`FixedCM.fixed_cm_of`));
* the core's `X1QuotLink` and `Q2.gH 89 = 2` (`⟨2⟩` has order `11` in `Δ(89)`: `2^11 ≡ 1 (mod 89)`);
* (M) `CMFixLink`: a geometric point `x` of the core's `X₁(89)` which is `(E/C, Q)`: it is not a
  cusp, its image on `Y = X_H` lies above `y` (it is `y^τ`, the conjugate of `(E, 𝒫)`), and an
  automorphism `α` of `E/C` with `α(Q) = cQ`,
  `c ≠ 0`, is an isomorphism `(E/C, Q) ≅ (E/C, cQ)`, so `⟨c⟩x = x` (moduli interpretation of `⟨c⟩`).

Proved here: the closed point of `x` has degree `≤ 11 · 2 = 22` (the fibres of `X₁(89) → Y` on
geometric points are `⟨2⟩`-orbits, `deg_le_ord`), so by `lem:CM` (`88 > 3 · 22`) `⟨c⟩` is `⟨±1⟩`,
i.e. `c = ±1`; `c = 0` is impossible as `α` is injective and `Q ≠ 0`.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Leaves.CMFix

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Narrow.WeilY89

variable {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G}

/-- The degree of the closed point of a geometric point `x` of `X₁(p)` is at most `n` times the
degree of the closed point of its image on `X_H`, if `(gH p)^n ≡ 1 (mod p)`: the geometric points of
`X₁(p)` above a geometric point of `X_H` form one `⟨gH p⟩`-orbit. -/
theorem deg_le_ord (hG : X1GeomLink G) (hQ : X1QuotLink Q2) {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn0 : 0 < n) (hn : (Q2.gH p) ^ n % p = 1) (hgp : ¬ p ∣ Q2.gH p) (x : G.Pt p) :
    X.deg (G.cl x) ≤ n * (Q2.XH p).deg ((Q2.XH p).cl (Q2.piHg p x)) := by
  classical
  have hYV := hQ.XH_valid hp h5
  have hV := hG.curve_valid hp h5
  have hpi := hQ.piH_valid hp h5
  set y := (Q2.XH p).cl (Q2.piHg p x) with hy
  have hfinY := hYV.finite_fibre y
  set T := hfinY.toFinset with hT
  let pre : (Q2.XH p).Pt → G.Pt p := fun t =>
    if h : ∃ z, Q2.piHg p z = t then h.choose else x
  have hpre : ∀ z, Q2.piHg p (pre (Q2.piHg p z)) = Q2.piHg p z := by
    intro z
    have h : ∃ z', Q2.piHg p z' = Q2.piHg p z := ⟨z, rfl⟩
    simp only [pre, h, ↓reduceDIte]
    exact h.choose_spec
  set S := T.biUnion (fun t => (Finset.range n).image (fun k => (G.gdia (Q2.gH p))^[k] (pre t)))
    with hS
  have hper : ∀ w : G.Pt p, Function.IsPeriodicPt (G.gdia (Q2.gH p)) n w := by
    intro w
    change (G.gdia (Q2.gH p))^[n] w = w
    rw [hG.gdia_iterate hp h5 hgp w n]
    exact hG.gdia_pm1 hp h5 _ w (Or.inl hn)
  have hclz : ∀ z : G.Pt p, (Q2.XH p).cl (Q2.piHg p z) = Q2.piH p (G.cl z) := fun z =>
    hpi.cl_fg z
  have hsub : (G.curve p).fibre (G.cl x) ⊆ ↑S := by
    intro z hz
    change G.cl z = G.cl x at hz
    have hzT : Q2.piHg p z ∈ T := by
      rw [hT, Set.Finite.mem_toFinset, GCurve.mem_fibre, hy, hclz, hclz, hz]
    obtain ⟨k, hk⟩ := (hQ.piH_orbit hp h5 (pre (Q2.piHg p z)) z).mp (hpre z)
    rw [hS, Finset.coe_biUnion]
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨Q2.piHg p z, hzT, k % n, Nat.mod_lt _ hn0,
      ((hper _).iterate_mod_apply k).trans hk.symm⟩
  have h1 : X.deg (G.cl x) ≤ S.card := by
    have e : X.deg (G.cl x) = ((G.curve p).fibre (G.cl x)).ncard := (hV.ncard_fibre _).symm
    rw [e, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet S)
  have h2 : S.card ≤ T.card * n := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ t ∈ T, ((Finset.range n).image (fun k => (G.gdia (Q2.gH p))^[k] (pre t))).card
        ≤ ∑ _t ∈ T, n := Finset.sum_le_sum fun t _ =>
          (Finset.card_image_le).trans (by rw [Finset.card_range])
      _ = T.card * n := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : T.card = (Q2.XH p).deg y := by
    rw [hT, ← Set.ncard_eq_toFinset_card _ hfinY, hYV.ncard_fibre]
  rw [← h3]
  calc X.deg (G.cl x) ≤ S.card := h1
    _ ≤ T.card * n := h2
    _ = n * T.card := mul_comm _ _

/-- The point `(E/C, Q)` of `X₁(89)` for the Weil data `W` at a closed point `y` of `Y = X_H`.
Categories: (M) model comparison. -/
structure CMFixLink (Q2 : X1Quot G) (y : (Q2.XH 89).Cl) (W : WeilPt) : Type where
  /-- the geometric point `(E/C, Q)` of `X₁(89)` -/
  x : G.Pt 89
  /-- (M) `(E/C, Q)` is not a cusp (`E/C` is an elliptic curve) -/
  nc : ¬ X.IsCusp (G.cl x)
  /-- (M) the image of `(E/C, Q)` on `Y = X_H` is `y^τ = (E/C, 𝒬)`, a geometric point above `y` (the
  conjugate of the geometric point `(E, 𝒫)` of `y` under the non-trivial automorphism `τ` of
  `K = ℚ(y)`) -/
  img : (Q2.XH 89).cl (Q2.piHg 89 x) = y
  /-- (M) moduli interpretation of `⟨c⟩ : (E', Q) ↦ (E', cQ)` and of `IsAut`: an automorphism `α`
  of the curve `E/C` with `α(Q) = cQ`, `c ≠ 0`, is an isomorphism `(E/C, Q) ≅ (E/C, cQ)`, so `⟨c⟩`
  fixes `x` -/
  aut_dia : ∀ α, W.IsAut α → ∀ c : ZMod 89, c ≠ 0 → α W.Q = c • W.Q → G.gdia c.val x = x

theorem p89 : (89 : ℕ).Prime := by norm_num

/-- **The field `WeilY89.WeilPt.Valid.cm_fix`** (exactly its type), from `lem:CM` of the core
(`X1GeomLink.cm_bound`), `X1QuotLink`, `Q2.gH 89 = 2`, `deg y ≤ 2` (a hypothesis of
`WeilInputs.valid`), `Q ≠ 0` (the (M) field `WeilPt.Valid.Q_ne`) and `CMFixLink`. -/
theorem cm_fix_of (hG : X1GeomLink G) (hQ : X1QuotLink Q2) (gH89 : Q2.gH 89 = 2)
    {y : (Q2.XH 89).Cl} (hy : (Q2.XH 89).deg y ≤ 2) {W : WeilPt} (hQne : W.Q ≠ 0)
    (L : CMFixLink Q2 y W) :
    ∀ α, W.IsAut α → ∀ c : ZMod 89, α W.Q = c • W.Q → c = 1 ∨ c = -1 := by
  intro α hα c hc
  have h5 : 5 ≤ 89 := by norm_num
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hQne (α.map_eq_zero_iff.mp hc)
  have hdeg : X.deg (G.cl L.x) ≤ 11 * 2 := by
    have := deg_le_ord hG hQ (n := 11) p89 h5 (by norm_num) (by rw [gH89]; norm_num) (by rw [gH89]; norm_num) L.x
    rw [L.img] at this
    nlinarith
  by_contra hne
  push Not at hne
  have hlt : c.val < 89 := ZMod.val_lt c
  have hb : ¬ 89 ∣ c.val := by
    intro h
    have : c.val = 0 := by
      rcases h with ⟨k, hk⟩
      rcases k with _ | k
      · simpa using hk
      · omega
    exact hc0 ((ZMod.val_eq_zero c).mp this)
  have hb1 : ¬ (c.val % 89 = 1 ∨ c.val % 89 = 89 - 1) := by
    rw [Nat.mod_eq_of_lt hlt]
    rintro (h | h)
    · apply hne.1
      rw [← ZMod.natCast_zmod_val c, h, Nat.cast_one]
    · apply hne.2
      rw [← ZMod.natCast_zmod_val c, h]
      decide
  have hcm := hG.cm_bound p89 h5 hb hb1 L.nc (L.aut_dia α hα c hc0 hc)
  omega

end Paper57.Stage3.Leaves.CMFix
