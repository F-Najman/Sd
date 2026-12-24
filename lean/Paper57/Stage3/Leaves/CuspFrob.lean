import Paper57.Stage3.Lemmas.Frob2
import Paper57.Stage3.Lemmas.Y73

/-!
# Paper 57, Stage 3, track F: the Frobenius on the non-rational cusps (`cusp_frob`)

The proofs of `lem:frob2` (`sections/05_local.tex`) and `lem:Y73` (`sections/06_exceptions.tex`) of
the manuscript `Overleaf manuscript` (d0a14d8) use, without citation, that the non-rational cusps of
`X₁(p)` are defined over `ℚ(ζ_p)^+`, that `σ_a : ζ_p ↦ ζ_p^a` acts on them as `⟨a⟩^{±1}`, and hence
that the Frobenius at a prime `ℓ ≠ p` acts on their reductions modulo `ℓ` as `⟨ℓ⟩^{±1}`. Track B
assumed the last consequence as the (O) fields `Frob2.Frob2Inputs.cusp_frob` and
`Y73.Y73Inputs.cusp_frob`. This module proves both fields (exactly their types) from

* (E) the Galois action on the cusps in characteristic `0`: Stevens, *The cuspidal group and special
  values of L-functions*, Trans. AMS 291 (1985), §4, p. 538, (4.4), and p. 539, (4.6)–(4.10)
  (citing Stevens, *Arithmetic on modular curves*, Theorem 1.3.1), checked in the local copy
  `Stevens1985_TAMS291_cuspidal_group.pdf` (PDF pages 20–21): in Shimura's
  canonical model of `X_{Γ₁(N)}` the cusps `[a/b]` are defined over `ℚ(ζ_N)`, `τ_r : ζ_N ↦ ζ_N^r`
  acts as the matrix `diag(1, r⁻¹)` (4.8) and the diamond operator `⟨r⟩` as `diag(r, r⁻¹)` (4.10), via
  `diag(r, s)·[a/b] = [ra/sb]` (4.6). For `N = p` prime the cusps with `p ∤ b` depend only on `±b mod p`
  ((4.4) (i)–(iii)), so on them `τ_r = ⟨r⟩`; the cusps with `p ∣ b` are fixed by every `τ_r`, i.e.
  rational. Stevens warns (after (4.10)) that his action of `⟨r⟩` is dual to the standard one, so
  for the paper's moduli interpretation `σ_r = ⟨r⟩^{±1}` on the non-rational cusps, with one sign;
* (E) the Frobenius at `ℓ` acts on `ℚ(ζ_p)`, `ℓ ≠ p`, as `τ_ℓ` (Washington, *Introduction to
  Cyclotomic Fields*, 2nd ed., Chapter 2, p. 14, the definition of `σ_p` after Lemma 2.12, local
  copy `Washington - Introduction to Cyclotomic Fields.pdf`);
* (M) the reduction of geometric points modulo a prime above `ℓ` (`X₁(p)` and `Y = X₁(73)/⟨2⟩` are
  proper and smooth over `ℤ_{(ℓ)}` for `ℓ ∈ {2, 3}`) commutes with the diamond operators and with `s`
  (they extend to the smooth models) and maps the Frobenius element to the `ℓ`-power Frobenius `Φ`,
  and every geometric point over a non-rational cusp of the special fibre is the reduction of a
  geometric point over a non-rational cusp (definition of `FKind.nonRatCusp`).

Proved here: `Φ = ⟨2⟩^{±1}` at every geometric point over a non-rational cusp of `X₁(p)_{𝔽₂}`
(`frob2_cusp_frob_of`), and `Φ = s` on `Y_{𝔽₃}` (`y73_cusp_frob_of`): if `σ₃ = ⟨3⟩^{-1}` on the cusps,
then `⟨3⟩σ₃ x = x` gives `⟨9⟩σ₃ x = ⟨3⟩x`, and `⟨9⟩ = ⟨-2^6⟩ = ⟨2⟩^6` (`9 · 512 = 72 · 64`,
`512 ≡ 1`, `72 ≡ -1 (mod 73)`), which is trivial on `Y`: this is `s^{-1} = s` for the involution `s`.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Leaves.CuspFrob

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage3.Lemmas

variable {X : X1Model}

/-- A geometric point of `X₁(p)` lies over a non-rational cusp: a cusp of degree `> 1` (for `p`
prime the cusps have degree `1` or `(p-1)/2`). -/
def NRCusp (G : X1Geom X) {p : ℕ} (x : G.Pt p) : Prop :=
  X.IsCusp (G.cl x) ∧ 1 < X.deg (G.cl x)

/-- The Galois action on the non-rational cusps in characteristic `0`: `σ` acts on the geometric
points over the non-rational cusps of `X₁(p)` as `⟨a⟩` (first case) or as `⟨a⟩^{-1}` (second case),
with one sign for all of them. -/
def CuspGal (G : X1Geom X) (p a : ℕ) (σ : G.Γ) : Prop :=
  (∀ x : G.Pt p, NRCusp G x → G.gal σ x = G.gdia a x) ∨
    (∀ x : G.Pt p, NRCusp G x → G.gdia a (G.gal σ x) = x)

/-! ## `lem:frob2` -/

/-- The narrower inputs replacing `Frob2.Frob2Inputs.cusp_frob` (for the data `D` of `X₁(p)_{𝔽₂}`
over `𝔽̄₂`), over the core's geometric points `G` of `X₁(p)`. Categories: (E) external theorem, (M)
model comparison. -/
structure Frob2CuspInputs {F : F2Model} (G : X1Geom X) (D : Frob2.Frob2Data F) : Type 1 where
  /-- a Frobenius element `σ₂ ∈ Gal(ℚ̄/ℚ)` at the prime `𝔓` of `ℚ̄` above `2` used for the
  reduction -/
  sigma2 : G.Γ
  /-- reduction modulo `𝔓` of geometric points of `X₁(p)` (to `X₁(p)_{𝔽₂}` over `𝔽̄₂`) -/
  red : {p : ℕ} → G.Pt p → D.Geo p
  /-- (E) Stevens 1985, p. 539, (4.6)–(4.10) with (4.4) (Shimura's canonical model: `τ_r = ⟨r⟩` on the
  cusps `[a/b]`, `p ∤ b`, the non-rational ones), and Washington, Chapter 2, p. 14 (`σ₂` acts on
  `ℚ(ζ_p)` as `τ₂`), with (M) the comparison of the paper's moduli interpretation and diamond
  operators with Shimura's canonical model and Stevens' `⟨r⟩` (up to `⟨r⟩ ↦ ⟨r⟩^{-1}`, Stevens'
  remark after (4.10); the comparison is the Atkin–Lehner involution `w_p` between the `(E, P)` model
  of the paper and the canonical model, Stage 3 review of track F, S1): `σ₂` acts on the non-rational
  cusps of `X₁(p)` as `⟨2⟩` or as `⟨2⟩^{-1}`. The gain over the replaced field is of category (an
  unreferenced statement modulo `2` becomes a referenced statement in characteristic `0` plus reduction
  links), not of logical strength (review F, S2). -/
  cusp_gal : ∀ {p : ℕ}, p.Prime → 5 ≤ p → CuspGal G p 2 sigma2
  /-- (M) every geometric point of `X₁(p)_{𝔽₂}` over a non-rational cusp is the reduction of a
  geometric point over a non-rational cusp of `X₁(p)` (`FKind.nonRatCusp`: the reductions of the cusps
  defined over `ℚ(ζ_p)^+`) -/
  red_surj : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p, F.kind (D.cl g) = FKind.nonRatCusp →
    ∃ x : G.Pt p, NRCusp G x ∧ red x = g
  /-- (M) reduction commutes with `⟨2⟩` (`⟨2⟩` extends to the smooth model over `ℤ_{(2)}`), at the
  non-rational cusps -/
  red_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : G.Pt p, NRCusp G x →
    red (G.gdia 2 x) = D.gdia 2 (red x)
  /-- (M) reduction maps the Frobenius element `σ₂` (in the decomposition group of `𝔓`) to the
  `2`-power Frobenius `Φ` of `X₁(p)_{𝔽₂}`, at the non-rational cusps -/
  red_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ x : G.Pt p, NRCusp G x →
    red (G.gal sigma2 x) = D.frob (red x)

/-- **The field `Frob2.Frob2Inputs.cusp_frob`** (exactly its type), from `Frob2CuspInputs` and the
core's `X1GeomLink` (Galois preserves the closed point below a geometric point). -/
theorem frob2_cusp_frob_of {F : F2Model} {G : X1Geom X} {D : Frob2.Frob2Data F}
    (hG : X1GeomLink G) (J : Frob2CuspInputs G D) :
    ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p,
      F.kind (D.cl g) = FKind.nonRatCusp → D.frob g = D.gdia 2 g ∨ D.gdia 2 (D.frob g) = g := by
  intro p hp h5 g hk
  obtain ⟨x, hx, rfl⟩ := J.red_surj hp h5 g hk
  have hσx : NRCusp G (G.gal J.sigma2 x) := by
    have e : G.cl (G.gal J.sigma2 x) = G.cl x := (hG.curve_valid hp h5).cl_gal J.sigma2 x
    unfold NRCusp; rw [e]; exact hx
  rcases J.cusp_gal hp h5 with h | h
  · left
    rw [← J.red_frob hp h5 x hx, h x hx, J.red_dia hp h5 x hx]
  · right
    rw [← J.red_frob hp h5 x hx, ← J.red_dia hp h5 _ hσx, h x hx]

/-- `Frob2.Frob2Inputs` with the (O) field `cusp_frob` replaced by `cusp : Frob2CuspInputs G D`. -/
structure Frob2InputsC (F : F2Model) (G : X1Geom X) : Type 1 where
  /-- the data -/
  D : Frob2.Frob2Data F
  /-- (M) as `Frob2Inputs.cl_surj` -/
  cl_surj : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, ∃ g, D.cl g = y
  /-- (M) as `Frob2Inputs.cl_frob` -/
  cl_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p, D.cl (D.frob g) = D.cl g
  /-- (M) as `Frob2Inputs.cl_gdia` -/
  cl_gdia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (g : D.Geo p), ¬ p ∣ a →
    D.cl (D.gdia a g) = F.dia a (D.cl g)
  /-- (E) as `Frob2Inputs.ss_frob` (`[NajmanBounds, Lemma 3.2]`) -/
  ss_frob : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : D.Geo p,
    F.kind (D.cl g) = FKind.supersingular → D.frob (D.frob g) = D.gdia 2 g
  /-- (E), (M) the narrower inputs of `cusp_frob` (`Frob2CuspInputs`) -/
  cusp : Frob2CuspInputs G D

/-- `Frob2.Frob2Inputs` from `Frob2InputsC` (`cusp_frob` by `frob2_cusp_frob_of`). -/
def Frob2InputsC.toFrob2Inputs {F : F2Model} {G : X1Geom X} (hG : X1GeomLink G)
    (I : Frob2InputsC F G) : Frob2.Frob2Inputs F :=
  ⟨I.D, I.cl_surj, I.cl_frob, I.cl_gdia, I.ss_frob, frob2_cusp_frob_of hG I.cusp⟩

/-! ## `lem:Y73` -/

/-- The narrower inputs replacing `Y73.Y73Inputs.cusp_frob` (for the data `D` of
`Y = X₁(73)/⟨2⟩`). Categories: (E) external theorem, (M) model comparison. -/
structure Y73CuspInputs {G : X1Geom X} {Q2 : X1Quot G} (D : Y73.Y73Data Q2) : Type 1 where
  /-- a Frobenius element `σ₃ ∈ Gal(ℚ̄/ℚ)` at the prime `𝔏` of `ℚ̄` above `3` used for the
  reduction -/
  sigma3 : G.Γ
  /-- reduction modulo `𝔏` of geometric points of `Y` (to `Y_{𝔽₃}` over `𝔽̄₃`; `Y` is proper with
  good reduction at `3`) -/
  redY : (Q2.XH 73).Pt → D.Geo3
  /-- (E) Stevens 1985, p. 539, (4.6)–(4.10) with (4.4), and Washington, Chapter 2, p. 14 (`σ₃` acts
  on `ℚ(ζ₇₃)` as `τ₃`), with (M) the comparison with Shimura's canonical model as in
  `Frob2CuspInputs.cusp_gal`: `σ₃` acts on the non-rational cusps of `X₁(73)` as `⟨3⟩` or as
  `⟨3⟩^{-1}` -/
  cusp_gal : CuspGal G 73 3 sigma3
  /-- (M) every geometric point of `Y_{𝔽₃}` over a non-rational cusp is the reduction of the image
  on `Y` of a geometric point over a non-rational cusp of `X₁(73)` -/
  red_surj : ∀ g : D.Geo3, D.kind3 (D.cl3 g) = FKind.nonRatCusp →
    ∃ x : G.Pt 73, NRCusp G x ∧ redY (Q2.piHg 73 x) = g
  /-- (M) reduction maps the Frobenius element `σ₃` (in the decomposition group of `𝔏`) to the
  `3`-power Frobenius `Φ` of `Y_{𝔽₃}` -/
  red_frob : ∀ y, redY ((Q2.XH 73).gal sigma3 y) = D.frob (redY y)
  /-- (M) reduction commutes with `s` (`s` extends to the smooth model over `ℤ_{(3)}`; as
  `Y73Inputs.red_s` on closed points) -/
  red_s : ∀ y, redY (D.sg y) = D.sg3 (redY y)

/-- `⟨9⟩ = ⟨2⟩^6` on `X₁(73)`: `9 · 512 = 72 · 64`, `512 ≡ 1`, `72 ≡ -1 (mod 73)`. -/
theorem gdia9 {G : X1Geom X} (hG : X1GeomLink G) (z : G.Pt 73) :
    G.gdia 9 z = (G.gdia 2)^[6] z := by
  have hp : (73 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 73 := by norm_num
  rw [hG.gdia_iterate hp h5 (by norm_num) z 6]
  calc G.gdia 9 z = G.gdia 512 (G.gdia 9 z) :=
        (hG.gdia_pm1 hp h5 512 _ (Or.inl (by norm_num))).symm
    _ = G.gdia (512 * 9) z := (hG.gdia_mul hp h5 512 9 z (by norm_num) (by norm_num)).symm
    _ = G.gdia (72 * 64) z := by norm_num
    _ = G.gdia 72 (G.gdia 64 z) := hG.gdia_mul hp h5 72 64 z (by norm_num) (by norm_num)
    _ = G.gdia 64 z := hG.gdia_pm1 hp h5 72 _ (Or.inr (by norm_num))
    _ = G.gdia (2 ^ 6) z := by norm_num

/-- **The field `Y73.Y73Inputs.cusp_frob`** (exactly its type), from `Y73CuspInputs`, the core's
`X1GeomLink` and `X1QuotLink`, `Q2.gH 73 = 2`, and the (M) relation `s ∘ π = π ∘ ⟨3⟩` (the field
`Y73Inputs.s_piH`). -/
theorem y73_cusp_frob_of {G : X1Geom X} {Q2 : X1Quot G} {D : Y73.Y73Data Q2}
    (hG : X1GeomLink G) (hQ : X1QuotLink Q2) (gH2 : Q2.gH 73 = 2)
    (s_piH : ∀ x : G.Pt 73, D.sg (Q2.piHg 73 x) = Q2.piHg 73 (G.gdia 3 x))
    (J : Y73CuspInputs D) :
    ∀ g, D.kind3 (D.cl3 g) = FKind.nonRatCusp → D.frob g = D.sg3 g := by
  intro g hk
  have hp : (73 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 73 := by norm_num
  obtain ⟨x, hx, rfl⟩ := J.red_surj g hk
  have hgal : Q2.piHg 73 (G.gal J.sigma3 x) = (Q2.XH 73).gal J.sigma3 (Q2.piHg 73 x) :=
    (hQ.piH_valid hp h5).gal_fg J.sigma3 x
  rw [← J.red_frob, ← hgal, ← J.red_s, s_piH]
  congr 1
  rcases J.cusp_gal with h | h
  · rw [h x hx]
  · -- `σ₃ = ⟨3⟩^{-1}`: `⟨3⟩ x = ⟨9⟩ σ₃ x = ⟨2⟩^6 σ₃ x`, which has the same image on `Y`
    have hx3 : G.gdia 3 x = (G.gdia (Q2.gH 73))^[6] (G.gal J.sigma3 x) := by
      conv_lhs => rw [← h x hx]
      rw [← hG.gdia_mul hp h5 3 3 _ (by norm_num) (by norm_num), gH2]
      exact gdia9 hG _
    exact (hQ.piH_orbit hp h5 _ (G.gdia 3 x)).mpr ⟨6, hx3⟩

end Paper57.Stage3.Leaves.CuspFrob
