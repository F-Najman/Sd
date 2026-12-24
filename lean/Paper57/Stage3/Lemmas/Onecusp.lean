import Paper57.Stage3.Lemmas.Dyadic

/-!
# Paper 57, Stage 3, track B: `lem:onecusp` for `ℓ = 2`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, `lem:onecusp`:

> Let `ℓ ≠ p` be primes, let `K` be a number field of degree `d`, let `E/K` be an elliptic curve with
> a point `P` of order `p`, and let `D₀` be the trace divisor of the point `(E, ⟨P⟩) ∈ X₀(p)(K)`. If
> `p` is not `ℓ`-admissible for `d`, then `D̄₀` (the reduction modulo `ℓ`) is `d` times one of the two
> cusps of `X₀(p)_{𝔽_ℓ}`.

> Proof. Let `v` be a prime of `K` above `ℓ`, with residue field `𝔽_{ℓ^f}`. If `E` had good reduction
> at `v`, then `P` would reduce to a point of order `p`, so `E` has bad reduction at `v`. The prime to
> `ℓ` torsion of `E(K_v)` injects into the group of components when the reduction is additive, so as
> this group has order at most `4`, the reduction is multiplicative. If `P` reduces to the identity
> component, then `p` divides `ℓ^f - 1` or `ℓ^f + 1`, so `f = d`, `v` is the only prime above `ℓ`,
> and […] `(E, ⟨P⟩)` reduces to the cusp `∞` at `v`. Otherwise `⟨P⟩ ≠ μ_p`, and `(E, ⟨P⟩)` reduces
> to the cusp `0` at `v`. Hence either all the points in the support of `D₀` reduce to `0`, or there
> is just one prime above `ℓ` and they all reduce to `∞`.

This module proves the field `DyadicInputs.onecusp` (`Dyadic.lean`, (O)) from `OnecuspInputs`:
the primes `v` of `K` above `2` with their residue degrees and ramification indices, the reduction
type of `E` at `v`, the embeddings `σ : K → ℚ̄` (the points of `D₀`) with the prime of `K` below a
fixed prime of `ℚ̄` above `2` (data); (E) facts from the reduction theory of elliptic curves and
`∑ e_v f_v = d`; (M) the identification of `D₀` (or `w_p D₀`) with an element of `Eff p d` when the
reduction is multiplicative at every place met by `D₀`, with `P` in the identity component of the
Néron model at all of them or at none (the Tate-curve step: `(E, ⟨P⟩)` then reduces to `∞`, resp.
`0`, everywhere). The cusp to which `(E, ⟨P⟩)` reduces no longer appears as data (Stage 3 reviews:
must-fix M1 of track B's review, should-fix S3 of the integration review). The case analysis of the proof is done here, including
**the case `p = 3`**, where the component group argument does not apply (the component group may
have order `3`): `3` is `2`-admissible for every `d ≥ 1`, as the curve `y² + y = x³` over `𝔽₂` has a
point of order `3` (`admissible2_three`, proved with mathlib's group law; the paper's proof tacitly
assumes `p ≥ 5`, which is harmless for this reason).
-/

namespace Paper57.Stage3.Lemmas.Onecusp

open Paper57 Paper57.Stage2.Bound Paper57.Stage3.Lemmas.Dyadic WeierstrassCurve

/-! ## `3` is `2`-admissible -/

/-- `𝔽₂` -/
abbrev F2 : Type := GaloisField 2 1

noncomputable instance : DecidableEq F2 := Classical.decEq _

theorem two_F2 : (2 : F2) = 0 := CharP.cast_eq_zero F2 2

/-- `y² + y = x³` over `𝔽₂`. -/
noncomputable def E3 : WeierstrassCurve F2 := ⟨0, 0, 1, 0, 0⟩

theorem E3_Δ : E3.Δ = 1 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E3]
  linear_combination (-14 : F2) * two_F2

instance : E3.IsElliptic := ⟨by rw [E3_Δ]; exact isUnit_one⟩

theorem ns00 : E3.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff']
  refine ⟨?_, ?_⟩
  · simp [Affine.equation_iff', E3]
  · right; simp [E3]

/-- The point `(0, 0)` of `y² + y = x³`. -/
noncomputable def P0 : E3.toAffine.Point := Affine.Point.some 0 0 ns00

theorem negY00 : E3.toAffine.negY 0 0 = -1 := by simp [Affine.negY, E3]

theorem two_P0 : P0 + P0 = -P0 := by
  have hy : (0 : F2) ≠ E3.toAffine.negY 0 0 := by rw [negY00]; simp
  rw [P0, Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq]
  constructor
  · simp [Affine.addX, E3]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, E3]

theorem three_P0 : 3 • P0 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, two_P0, one_nsmul, neg_add_cancel]

theorem P0_ne : P0 ≠ 0 := by simp [P0]

theorem addOrderOf_P0 : addOrderOf P0 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact addOrderOf_eq_prime three_P0 P0_ne

/-- **`3` is `2`-admissible for every `d ≥ 1`**: `3 ∣ #E(𝔽₂)` for `E : y² + y = x³`. -/
theorem admissible2_three (d : ℕ) (hd : 1 ≤ d) : Admissible2 d 3 := by
  refine Or.inl ⟨1, le_rfl, hd, E3, inferInstance, ?_⟩
  rw [← addOrderOf_P0]
  exact addOrderOf_dvd_natCard P0

/-! ## The data and the inputs -/

/-- The reduction type of `E` at a prime `v` above `2`: good, additive, multiplicative with `P`
reducing into the identity component of the Néron model, multiplicative otherwise. -/
inductive RedType
  | good
  | additive
  | multId
  | multNonId
  deriving DecidableEq

/-- Data for `lem:onecusp` (`ℓ = 2`), for a witness `w = (K, E, P)` of `PointOfOrder d p`. -/
structure OnecuspData : Type 1 where
  /-- the primes of `K` above `2` -/
  Plc : {d p : ℕ} → PointOfOrder d p → Type
  [plcFin : ∀ {d p : ℕ} (w : PointOfOrder d p), Fintype (Plc w)]
  /-- the residue degree `f_v` -/
  fv : {d p : ℕ} → {w : PointOfOrder d p} → Plc w → ℕ
  /-- the ramification index `e_v` -/
  ev : {d p : ℕ} → {w : PointOfOrder d p} → Plc w → ℕ
  /-- the reduction type of `E` at `v` -/
  rt : {d p : ℕ} → {w : PointOfOrder d p} → Plc w → RedType
  /-- the embeddings `σ : K → ℚ̄` (the points of the trace divisor `D₀` of `(E, ⟨P⟩)` on `X₀(p)`) -/
  Emb : {d p : ℕ} → PointOfOrder d p → Type
  /-- the prime of `K` below a fixed prime `v̄` of `ℚ̄` above `2`, via `σ` (not assumed surjective,
  and `Emb w` is not assumed non-empty; neither is needed) -/
  plc : {d p : ℕ} → {w : PointOfOrder d p} → Emb w → Plc w

attribute [instance] OnecuspData.plcFin

/-- The narrower inputs of `lem:onecusp` for `ℓ = 2`, over the data `D` of `prop:dyadic`. Categories:
(E) external theorem, (M) model comparison. -/
structure OnecuspInputs (D : DyadicData) : Type 1 where
  /-- the data -/
  O : OnecuspData
  /-- (M) data: if `E` has multiplicative reduction at every prime `v ∣ 2` met by the points of `D₀`,
  with `P` in the identity component of the Néron model at all of them (`b`) or at none of them (not
  `b`), so that all the points of `D₀` reduce to the cusp `∞` (if `b`), resp. `0` (if not `b`), then
  `D₀` (if `b`), resp. `w_p D₀` (if not `b`; `w_p` swaps the two cusps and commutes with reduction),
  is an effective divisor of degree `d` over `ℚ` reducing to `d∞`, i.e. an element of `Eff p d`.
  (Stage 3 review of track B, must-fix M1: the hypothesis was "`cuspInf` is constant", which for
  `b = false` also covers good reduction, where neither divisor reduces to `d∞`.) -/
  toEff : {d p : ℕ} → (w : PointOfOrder d p) → p.Prime → p ≠ 2 → (b : Bool) →
    (∀ σ : O.Emb w, O.rt (O.plc σ) = if b then RedType.multId else RedType.multNonId) → D.Eff p d
  /-- (M) `D₀` and `w_p D₀` have no cusps in their support (`(E, ⟨P⟩)` is a non-cuspidal point), so
  `2D₀ ≠ 2d∞` -/
  toEff_ne : ∀ {d p : ℕ} (w : PointOfOrder d p) (hp : p.Prime) (hp2 : p ≠ 2) (b : Bool)
    (h : ∀ σ, O.rt (O.plc σ) = if b then RedType.multId else RedType.multNonId),
    D.dbl (toEff w hp hp2 b h) ≠ D.inf p (2 * d)
  /-- (M) residue degrees and ramification indices are positive -/
  fv_pos : ∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), 1 ≤ O.fv v
  ev_pos : ∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), 1 ≤ O.ev v
  /-- (E) `∑_{v ∣ 2} e_v f_v = [K : ℚ] = d` (`[Neukirch, Proposition I.8.2]`) -/
  sum_ef : ∀ {d p : ℕ} (w : PointOfOrder d p), ∑ v : O.Plc w, O.ev v * O.fv v = d
  /-- (E) good reduction at `v`: `P` reduces to a point of order `p` of the reduced curve over the
  residue field `𝔽_{2^{f_v}}` (reduction is injective on the prime-to-`2` torsion,
  `[Silverman, Proposition VII.3.1 b)]`) -/
  good : ∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), O.rt v = RedType.good → p.Prime → p ≠ 2 →
    ∃ E' : WeierstrassCurve (GaloisField 2 (O.fv v)), E'.IsElliptic ∧
      p ∣ Nat.card E'.toAffine.Point
  /-- (E) additive reduction at `v`: `E₀(K_v)/E₁(K_v) ≅ Ẽ_ns(𝔽_{2^f}) = 𝔽_{2^f}^+` and `E₁(K_v)`
  are `2`-groups (`[Silverman, Propositions VII.2.1 and VII.2.2]`), so the prime-to-`2` torsion of
  `E(K_v)` injects into `E(K_v)/E₀(K_v)`, which has order at most `4` (`[Silverman, Theorem VII.6.1]`,
  Kodaira–Néron); hence `p ≤ 4` -/
  additive : ∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), O.rt v = RedType.additive →
    p.Prime → p ≠ 2 → p ≤ 4
  /-- (E) multiplicative reduction with `P` in the identity component: `E₀(K_v)/E₁(K_v) ≅
  Ẽ_ns(𝔽_{2^f})`, which is `𝔽_{2^f}^×` (split) or of order `2^f + 1` (non-split), and `E₁(K_v)` is a
  pro-`2` group (`[Silverman, Propositions VII.2.1 and VII.2.2]`), so `p ∣ 2^f - 1` or
  `p ∣ 2^f + 1` -/
  multId : ∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), O.rt v = RedType.multId →
    p.Prime → p ≠ 2 → p ∣ 2 ^ O.fv v - 1 ∨ p ∣ 2 ^ O.fv v + 1

/-! ## `lem:onecusp` -/

/-- **The field `DyadicInputs.onecusp`** (`lem:onecusp` for `ℓ = 2`, with the moduli step). -/
theorem onecusp_of {D : DyadicData} (I : OnecuspInputs D) :
    ∀ d p : ℕ, 1 ≤ d → p.Prime → p ≠ 2 → p ∈ S d → ¬ Admissible2 d p →
      ∃ D₀ : D.Eff p d, D.dbl D₀ ≠ D.inf p (2 * d) := by
  classical
  intro d p hd hp hp2 hS hadm
  obtain ⟨-, ⟨w⟩⟩ := hS
  -- `p ≥ 5`: `p = 3` is `2`-admissible
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    by_contra hlt
    interval_cases p
    · exact hp2 rfl
    · exact hadm (admissible2_three d hd)
    · exact absurd hp (by norm_num)
  -- `e_v f_v ≤ d`
  have hle : ∀ v : I.O.Plc w, I.O.ev v * I.O.fv v ≤ d := fun v => by
    have h1 := I.sum_ef w
    have h2 := Finset.single_le_sum (f := fun v => I.O.ev v * I.O.fv v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
    exact le_of_le_of_eq h2 h1
  have hfle : ∀ v : I.O.Plc w, I.O.fv v ≤ d := fun v =>
    le_trans (Nat.le_mul_of_pos_left _ (I.ev_pos v)) (hle v)
  -- the reduction is multiplicative everywhere
  have hmult : ∀ v : I.O.Plc w, I.O.rt v = RedType.multId ∨ I.O.rt v = RedType.multNonId := by
    intro v
    rcases h : I.O.rt v
    · obtain ⟨E', hE', hdvd⟩ := I.good v h hp hp2
      exact absurd (Or.inl ⟨I.O.fv v, I.fv_pos v, hfle v, E', hE', hdvd⟩) hadm
    · have := I.additive v h hp hp2; omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases hex : ∃ σ : I.O.Emb w, I.O.rt (I.O.plc σ) = RedType.multId
  · obtain ⟨σ0, hσ0⟩ := hex
    set v0 := I.O.plc σ0
    have hv0 : I.O.rt v0 = RedType.multId := hσ0
    -- `f_{v₀} = d`
    have hfd : I.O.fv v0 = d := by
      by_contra hne
      have hlt : I.O.fv v0 < d := lt_of_le_of_ne (hfle v0) hne
      exact hadm (Or.inr ⟨I.O.fv v0, I.fv_pos v0, hlt, I.multId v0 hv0 hp hp2⟩)
    -- so `v₀` is the only prime above `2`
    have honly : ∀ v : I.O.Plc w, v = v0 := by
      intro v
      by_contra hne
      have hsum := I.sum_ef w
      have h2 : I.O.ev v0 * I.O.fv v0 + I.O.ev v * I.O.fv v ≤
          ∑ v : I.O.Plc w, I.O.ev v * I.O.fv v := by
        rw [← Finset.sum_pair (f := fun v => I.O.ev v * I.O.fv v) (Ne.symm hne)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 := Nat.le_mul_of_pos_left (I.O.fv v0) (I.ev_pos v0)
      have h4 := Nat.mul_le_mul (I.ev_pos v) (I.fv_pos v)
      omega
    have hall : ∀ σ : I.O.Emb w, I.O.rt (I.O.plc σ) =
        if true then RedType.multId else RedType.multNonId := fun σ => by
      rw [honly (I.O.plc σ)]; exact hv0
    exact ⟨I.toEff w hp hp2 true hall, I.toEff_ne w hp hp2 true hall⟩
  · push Not at hex
    have hall : ∀ σ : I.O.Emb w, I.O.rt (I.O.plc σ) =
        if false then RedType.multId else RedType.multNonId := fun σ => by
      rcases hmult (I.O.plc σ) with h | h
      · exact absurd h (hex σ)
      · simpa using h
    exact ⟨I.toEff w hp hp2 false hall, I.toEff_ne w hp hp2 false hall⟩

/-- `prop:dyadic` inputs with `lem:onecusp` replaced by `OnecuspInputs`. -/
structure DyadicInputsB (W : ℕ → ℕ → Prop) : Type 1 where
  /-- the data of `prop:dyadic` -/
  D : DyadicData
  /-- the narrower inputs of `lem:onecusp` ((E), (M)) -/
  oc : OnecuspInputs D
  /-- the other inputs of `prop:dyadic` ((E), (O) `lem:dyadic`, (M)) -/
  rest : DyadicRest W D

/-- `DyadicInputs` from `DyadicInputsB` (`onecusp` by `onecusp_of`). -/
def DyadicInputsB.toDyadicInputs {W : ℕ → ℕ → Prop} (I : DyadicInputsB W) : DyadicInputs W :=
  ⟨I.D, onecusp_of I.oc, I.rest⟩

/-- **The Stage 2 field `CorBoundInputs.dyadic`** from `DyadicInputsB`. -/
theorem dyadic_ofB {W : ℕ → ℕ → Prop} (I : DyadicInputsB W) :
    ∀ d p : ℕ, 1 ≤ d → p.Prime → p ≠ 2 → W p (2 * d) → p ∈ S d → Admissible2 d p :=
  dyadic_of I.toDyadicInputs

end Paper57.Stage3.Lemmas.Onecusp
