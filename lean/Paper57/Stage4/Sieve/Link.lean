import Paper57.Stage4.Sieve.Cert
import Paper57.Stage2.Sieve.Divisors
import Paper57.Stage2.Stab.Core
import Paper57.Stage3.Unify.Census

/-!
# Paper 57, Stage 4, track S: the meaning of `HeckeF2.Principal` and the identification of a
`lem:mult` certificate

* `PrincipalLink`: the (M) link between the abstract predicate `HeckeF2.Principal` of Stage 2
  (`Stage2/Sieve/Divisors.lean`: "the divisor of a rational function on `X₁(p)_{𝔽₂}`") and
  TauCeti's principal divisors on the function field `K` of `X₁(p)_{𝔽₂}` (`IsFunctionField 𝔽₂ K`):
  the closed points of the Stage 2 model are the places of `K/𝔽₂` (`pt`, bijective), and
  `H.Principal D ↔ ∃ z ∈ K^×, div z = pt_* D`.
* `MultIdent`: the (M) identification of an archive certificate `C` (a `SrcCert`) with `lem:mult`
  for a divisor `D` of the Stage 2 model: `pt_* D = U - V` with `V ≥ 0`, and the evaluation rows
  of `C` are the jets of the basis `s` along `U` and `V` (`SrcEval`).
* `not_principal_of_ident`: from `PrincipalLink`, `SectionRing` (the multiplication table),
  `MultIdent` and a successful kernel check, `¬ H.Principal D`.
* `sieveDiv_dia`, `not_principal_sieveDiv_dia`: transport of the sieve divisor along a diamond
  operator, from Stage 3's `F2Equiv` and Stage 2's `F2DiaLink` (both already inputs of the Stage 3
  endpoint: `equiv`, `fdia`).
-/

namespace Paper57.Stage4.Sieve

open TauCeti Paper57.Stage2.Sieve

variable {F : F2Model} {H : HeckeF2 F} {p : ℕ}

/-- (M) **The exact geometric meaning of `HeckeF2.Principal` at `p`.** `K` is the function field of
`X₁(p)_{𝔽₂}` over `𝔽₂` (an algebraic function field in TauCeti's sense, `hK`), `pt` identifies the
closed points of the Stage 2 model of `X₁(p)_{𝔽₂}` with the places of `K/𝔽₂`, and a divisor of the
Stage 2 model is principal iff its image is the divisor of a non-zero rational function. -/
structure PrincipalLink (F : F2Model) (H : HeckeF2 F) (p : ℕ) (K : Type*) [Field K]
    [Algebra (ZMod 2) K] (hK : IsFunctionField (ZMod 2) K) (pt : F.Pt p → Place (ZMod 2) K) :
    Prop where
  /-- (M) the closed points of `X₁(p)_{𝔽₂}` are the places of its function field (not used by
  the derivations; part of the meaning of `pt`) -/
  pt_bij : Function.Bijective pt
  /-- (M) `Principal D ↔ ∃ z ∈ K^×, div z = D` (`Stage2/Sieve/Divisors.lean`, `HeckeF2.Principal`) -/
  principal_iff : ∀ D : F.Div p, H.Principal D ↔
    ∃ z : Kˣ, Divisor.principal hK z = Finsupp.mapDomain pt D

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- (M) with (F) data. **Identification of a `lem:mult` certificate** `C` with the divisor `D` of the Stage 2
model: `pt_* D = U - V` with `U, V` effective (the archive's `positive_support` and
`negative_support`: the closed points of `D` as families of jets, computed from the 3-isogenies and
the diamond action), and the evaluation rows of `C` are the jets of the basis `s` along `U` and `V`
(`SrcEval`). -/
def MultIdent (pt : F.Pt p → Place (ZMod 2) K) (A : Divisor (ZMod 2) K) (n : ℕ) (s : ℕ → K)
    (D : F.Div p) (C : SrcCert) : Prop :=
  ∃ U V : Divisor (ZMod 2) K, Finsupp.mapDomain pt D = U - V ∧ 0 ≤ V ∧ SrcEval A n s U V C

/-- **A certificate excludes the divisor**: `PrincipalLink` + `SectionRing` + `MultIdent` + the
kernel check give `¬ H.Principal D`. -/
theorem not_principal_of_ident {hK : IsFunctionField (ZMod 2) K} {pt : F.Pt p → Place (ZMod 2) K}
    (L : PrincipalLink F H p K hK pt) {A : Divisor (ZMod 2) K} {n N : ℕ} {T : List (List ℕ)}
    {s q : ℕ → K} (R : SectionRing A n N T s q) {D : F.Div p} {C : SrcCert}
    (I : MultIdent pt A n s D C) (hc : C.check n N T = true) : ¬ H.Principal D := by
  obtain ⟨U, V, hD, hV, E⟩ := I
  rw [L.principal_iff, hD]
  exact not_principal_of_check hK R hV E hc

/-! ### Transport along the diamond operators -/

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- `(⟨a⟩ - 1) A_q ⟨b⟩x = ⟨b⟩ (⟨a⟩ - 1) A_q x`. -/
lemma sieveDiv_dia (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a b : ℕ}
    (q : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (x : F.Pt p) :
    H.sieveDiv a q {F.dia b x} = F.tr (F.dia b) (H.sieveDiv a q {x}) := by
  have hcomm : (F.dia a : F.Pt p → F.Pt p) ∘ F.dia b = F.dia b ∘ F.dia a := by
    funext y
    simp only [Function.comp]
    rw [← DL.dia_mul hp h5 a b y ha hb, ← DL.dia_mul hp h5 b a y hb ha, mul_comm]
  have h1 : F.divOf ({F.dia b x} : Multiset (F.Pt p)) = F.tr (F.dia b) (F.divOf {x}) := by
    rw [← F2Model.divOf_map]; simp
  unfold HeckeF2.sieveDiv
  rw [h1, E.A_dia hp h5 b hb, map_sub, ← F2Model.tr_comp, ← F2Model.tr_comp, hcomm]

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- Non-principality of the sieve divisor is invariant under the diamond operators. -/
lemma not_principal_sieveDiv_dia (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p)
    {a b : ℕ} (q : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (x : F.Pt p)
    (h : ¬ H.Principal (H.sieveDiv a q {x})) : ¬ H.Principal (H.sieveDiv a q {F.dia b x}) := by
  rw [sieveDiv_dia E DL hp h5 q ha hb, E.principal_dia hp h5 b hb]
  exact h

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- `α A_q ⟨b⟩x = ⟨b⟩ α A_q x` for `α = ∑ c ⟨a⟩^e`. -/
lemma alphaDiv_dia (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a b : ℕ}
    (α : List (ℤ × ℕ)) (q : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (x : F.Pt p) :
    H.alphaDiv a α q {F.dia b x} = F.tr (F.dia b) (H.alphaDiv a α q {x}) := by
  have hcomm : Function.Commute (F.dia a : F.Pt p → F.Pt p) (F.dia b) := by
    intro y
    rw [← DL.dia_mul hp h5 a b y ha hb, ← DL.dia_mul hp h5 b a y hb ha, mul_comm]
  have h1 : F.divOf ({F.dia b x} : Multiset (F.Pt p)) = F.tr (F.dia b) (F.divOf {x}) := by
    rw [← F2Model.divOf_map]; simp
  unfold HeckeF2.alphaDiv
  rw [h1, E.A_dia hp h5 b hb]
  induction α with
  | nil => simp
  | cons ce α ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_zsmul, ih]
    congr 2
    rw [← F2Model.tr_comp, ← F2Model.tr_comp, (hcomm.iterate_left ce.2).comp_eq]

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- Non-principality of `α A_q x` is invariant under the diamond operators. -/
lemma not_principal_alphaDiv_dia (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p)
    {a b : ℕ} (α : List (ℤ × ℕ)) (q : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (x : F.Pt p)
    (h : ¬ H.Principal (H.alphaDiv a α q {x})) : ¬ H.Principal (H.alphaDiv a α q {F.dia b x}) := by
  rw [alphaDiv_dia E DL hp h5 α q ha hb, E.principal_dia hp h5 b hb]
  exact h

/-- A diamond of order `k > 0` in `Δ(p)` is prime to `p`. -/
lemma not_dvd_of_isDiamondOrder {p a k : ℕ} (hp : p.Prime) (h : Paper57.IsDiamondOrder p a k) :
    ¬ p ∣ a := by
  intro hd
  obtain ⟨hk, h1, -⟩ := h
  have h0 : a ^ k % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd (by omega))
  have := hp.two_le
  omega

end Paper57.Stage4.Sieve
