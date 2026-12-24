import Paper57.Stage2.Sieve.Divisors

/-!
# Paper 57, Stage 3, track B: `lem:frob2`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/05_local.tex`, `lem:frob2`:

> Every supersingular closed point and every non-rational cusp of `X₁(p)_{𝔽₂}` is fixed by `⟨2⟩`.

> Proof. A closed point of `X₁(p)_{𝔽₂}` is an orbit of the Frobenius `Φ` on the geometric points,
> and `Φ` commutes with `⟨2⟩`, which is defined over `𝔽₂`. So it is enough to show that `⟨2⟩x` lies
> in the orbit of `x` for every supersingular point and every non-rational cusp `x`. At the
> supersingular points `Φ² = ⟨2⟩` `[NajmanBounds, Lemma 3.2]`, and on the non-rational cusps, which
> are defined over `ℚ(ζ_p)^+`, `Φ` acts as `⟨2⟩` or `⟨2⟩^{-1}`.

This module proves the Stage 2 field `StabInputs.frob2` (`Stage2/Stab/Core.lean`; also the
argument `frob2` of `StabInputs.ofBase`) from `Frob2Inputs F`: the geometric points of
`X₁(p)_{𝔽₂}` over `𝔽̄₂` with `Φ` and `⟨a⟩` (data), the (M) facts that closed points lie under
geometric points, are `Φ`-stable, and that `⟨a⟩` on geometric points lies over `⟨a⟩` on closed points
(`⟨a⟩` is defined over `𝔽₂`), (E) `[NajmanBounds, Lemma 3.2]` and (M) the Frobenius action on the
non-rational cusps.
-/

namespace Paper57.Stage3.Lemmas.Frob2

open Paper57.Stage2 Paper57.Stage2.Sieve

/-- The geometric points of the curves `X₁(p)_{𝔽₂}` (over `𝔽̄₂`), with the `2`-power Frobenius
`Φ` and the diamond operators. -/
structure Frob2Data (F : F2Model) : Type 1 where
  /-- the geometric points of `X₁(p)_{𝔽₂}` -/
  Geo : ℕ → Type
  /-- the closed point below a geometric point -/
  cl : {p : ℕ} → Geo p → F.Pt p
  /-- the `2`-power Frobenius `Φ` -/
  frob : {p : ℕ} → Geo p → Geo p
  /-- `⟨a⟩` on geometric points -/
  gdia : {p : ℕ} → ℕ → Geo p → Geo p

/-- The narrower inputs of `lem:frob2`, for primes `p ≥ 5`. Categories: (E) external theorem, (M)
model comparison. -/
structure Frob2Inputs (F : F2Model) : Type 1 where
  /-- the data -/
  D : Frob2Data F
  /-- (M) every closed point has a geometric point -/
  cl_surj : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, ∃ g, D.cl g = y
  /-- (M) closed points are unions of `Φ`-orbits: `Φ` preserves the closed point below a geometric
  point -/
  cl_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p, D.cl (D.frob g) = D.cl g
  /-- (M) `⟨a⟩` is defined over `𝔽₂`: on geometric points it lies over `⟨a⟩` on closed points -/
  cl_gdia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (g : D.Geo p), ¬ p ∣ a →
    D.cl (D.gdia a g) = F.dia a (D.cl g)
  /-- (E) `[NajmanBounds, Lemma 3.2]`: `Φ² = ⟨2⟩` on the supersingular points of `X₁(p)_{𝔽₂}` -/
  ss_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p,
    F.kind (D.cl g) = FKind.supersingular → D.frob (D.frob g) = D.gdia 2 g
  /-- (O; stated without citation in the proof of `lem:frob2`; a fact about the Galois action on the
  cusps, not a model comparison) the non-rational cusps of `X₁(p)` are defined over `ℚ(ζ_p)^+`, and `σ_a : ζ_p ↦ ζ_p^a`
  acts on them as `⟨a⟩^{±1}`; reducing modulo `2` (`σ_2` reduces to `Φ`), `Φ` acts on the
  geometric points of the non-rational cusps of `X₁(p)_{𝔽₂}` as `⟨2⟩` or as `⟨2⟩^{-1}` (stated
  pointwise, which is weaker) -/
  cusp_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p,
    F.kind (D.cl g) = FKind.nonRatCusp → D.frob g = D.gdia 2 g ∨ D.gdia 2 (D.frob g) = g

/-- **`lem:frob2`** (the Stage 2 field `StabInputs.frob2`): `⟨2⟩` fixes every supersingular closed
point and every non-rational cusp of `X₁(p)_{𝔽₂}`, for primes `p ≥ 5`.

Proof (the paper's): take a geometric point `g` of `y`; `⟨2⟩y` is the closed point of `⟨2⟩g`, which
is `Φ²g` (supersingular) or `Φg` (non-rational cusp, `Φ = ⟨2⟩`), and these lie over `y`; if
`Φ = ⟨2⟩^{-1}` at `g`, then `⟨2⟩` maps the closed point `y` of `Φg` to the closed point of `g`. -/
theorem frob2_of {F : F2Model} (I : Frob2Inputs F) :
    ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p,
      (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) → F.dia 2 y = y := by
  intro p hp h5 y hk
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  obtain ⟨g, rfl⟩ := I.cl_surj hp h5 y
  rcases hk with hk | hk
  · rw [← I.cl_gdia hp h5 2 g h2, ← I.ss_frob hp h5 g hk, I.cl_frob hp h5, I.cl_frob hp h5]
  · rcases I.cusp_frob hp h5 g hk with h | h
    · rw [← I.cl_gdia hp h5 2 g h2, ← h, I.cl_frob hp h5]
    · have := I.cl_gdia hp h5 2 (I.D.frob g) h2
      rw [h, I.cl_frob hp h5] at this
      exact this.symm

end Paper57.Stage3.Lemmas.Frob2
