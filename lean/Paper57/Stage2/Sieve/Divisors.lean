import Paper57.Stage2.Interface
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Paper 57, Stage 2, track A: closed points and divisors of `X₁(p)_{𝔽₂}`, Hecke data

Common API (intended to be shareable: `Paper57.Stage2.Sieve.Divisors`). Paper:
`sections/02_notation.tex` (`sec:trace`, the operators `A_q`, `lem:mult`) and
`sections/05_local.tex` (`sec:census`, `lem:hecke`).

* `F2Model`: abstract data for the closed points of `X₁(p)_{𝔽₂}` (mathlib has no modular curves):
  all closed points, *including* the `𝔽₂`-rational cusps, with their `kind`
  (`FKind`: ordinary, supersingular, `𝔽₂`-rational cusp, non-rational cusp), their degree over
  `𝔽₂`, and the diamond operators `dia a` acting on closed points.
* `F2Model.Div p`: divisors on `X₁(p)_{𝔽₂}`, i.e. finitely supported `ℤ`-valued functions on the
  closed points (`F.Pt p →₀ ℤ`); `divOf Z` is the divisor of a multiset of closed points (an
  effective divisor), `divDeg` the degree of a multiset of closed points.
* `F2Model.tr f`: push-forward of divisors along a map of closed points (for `f = dia a` this is the
  action of `⟨a⟩` on divisors).
* `HeckeF2 F`: the Hecke operators `A q` on divisors of `X₁(p)_{𝔽₂}` (`q` odd, `q ≠ p`; defined by
  reduction from `A_q = T_q - 1 - q⟨q⟩`), and an abstract predicate `Principal` (the divisor of a
  rational function on `X₁(p)_{𝔽₂}`).
* `HeckeF2.sieveDiv H a q Z = (⟨a⟩ - 1) A_q Z`, the divisor tested in the sieve for
  `α = ⟨a⟩ - 1` (Table `alpha`, "other `p`").
* `HeckeEquiv`: the (M) facts on these data that the sieve uses: the diamond operators preserve
  degree and kind, commute with each other and with `A_q`, and preserve principality.
-/

namespace Paper57.Stage2.Sieve

/-- The kind of a closed point of `X₁(p)_{𝔽₂}` (`sec:census`): ordinary (`j ≠ 0`), supersingular
(`j = 0`), an `𝔽₂`-rational cusp (the reduction of a rational cusp), or a non-rational cusp (the
reduction of the cusps defined over `ℚ(ζ_p)^+`). -/
inductive FKind
  | ordinary
  | supersingular
  | ratCusp
  | nonRatCusp
  deriving DecidableEq, Repr

/-- Abstract data for the closed points of the curves `X₁(p)_{𝔽₂}`. -/
structure F2Model : Type 1 where
  /-- all the closed points of `X₁(p)_{𝔽₂}`, including the `𝔽₂`-rational cusps -/
  Pt : ℕ → Type
  /-- the kind of a closed point -/
  kind : {p : ℕ} → Pt p → FKind
  /-- the degree `[𝔽₂(y) : 𝔽₂]` of a closed point -/
  deg : {p : ℕ} → Pt p → ℕ
  /-- the diamond operator `⟨a⟩` acting on closed points (for `a` prime to `p`) -/
  dia : {p : ℕ} → ℕ → Pt p → Pt p

namespace F2Model

variable (F : F2Model)

/-- Divisors on `X₁(p)_{𝔽₂}`. -/
abbrev Div (p : ℕ) : Type := F.Pt p →₀ ℤ

/-- The (effective) divisor of a multiset of closed points. -/
noncomputable def divOf {p : ℕ} (Z : Multiset (F.Pt p)) : F.Div p :=
  (Z.map fun y => Finsupp.single y (1 : ℤ)).sum

/-- The degree of an effective divisor given as a multiset of closed points. -/
def divDeg {p : ℕ} (Z : Multiset (F.Pt p)) : ℕ := (Z.map F.deg).sum

/-- Push-forward of divisors along a map of closed points. -/
noncomputable def tr {p : ℕ} (f : F.Pt p → F.Pt p) : F.Div p →+ F.Div p :=
  Finsupp.mapDomain.addMonoidHom f

variable {F}

@[simp] lemma divOf_zero {p : ℕ} : F.divOf (0 : Multiset (F.Pt p)) = 0 := by
  simp [divOf]

lemma divOf_add {p : ℕ} (Z₁ Z₂ : Multiset (F.Pt p)) :
    F.divOf (Z₁ + Z₂) = F.divOf Z₁ + F.divOf Z₂ := by
  simp [divOf, Multiset.map_add, Multiset.sum_add]

lemma divOf_cons {p : ℕ} (y : F.Pt p) (Z : Multiset (F.Pt p)) :
    F.divOf (y ::ₘ Z) = Finsupp.single y 1 + F.divOf Z := by
  simp [divOf]

/-- The divisor of the image of a multiset is the push-forward of its divisor. -/
lemma divOf_map {p : ℕ} (f : F.Pt p → F.Pt p) (Z : Multiset (F.Pt p)) :
    F.divOf (Z.map f) = F.tr f (F.divOf Z) := by
  induction Z using Multiset.induction_on with
  | empty => simp [tr]
  | cons y Z ih =>
    rw [Multiset.map_cons, divOf_cons, divOf_cons, map_add, ih]
    simp [tr, Finsupp.mapDomain_single]

lemma tr_comp {p : ℕ} (f g : F.Pt p → F.Pt p) (B : F.Div p) :
    F.tr (f ∘ g) B = F.tr f (F.tr g B) :=
  Finsupp.mapDomain_comp

lemma tr_id {p : ℕ} (B : F.Div p) : F.tr id B = B :=
  Finsupp.mapDomain_id

lemma divDeg_add {p : ℕ} (Z₁ Z₂ : Multiset (F.Pt p)) :
    F.divDeg (Z₁ + Z₂) = F.divDeg Z₁ + F.divDeg Z₂ := by
  simp [divDeg, Multiset.map_add, Multiset.sum_add]

end F2Model

/-- Hecke data on the divisors of `X₁(p)_{𝔽₂}`: the reduction of `A_q = T_q - 1 - q⟨q⟩` (for odd
`q ≠ p`) and the predicate "principal". Abstract (no Jacobians in mathlib). -/
structure HeckeF2 (F : F2Model) : Type where
  /-- `A_q` acting on divisors of `X₁(p)_{𝔽₂}` -/
  A : {p : ℕ} → ℕ → F.Div p →+ F.Div p
  /-- the divisor is principal on `X₁(p)_{𝔽₂}` -/
  Principal : {p : ℕ} → F.Div p → Prop

namespace HeckeF2

variable {F : F2Model} (H : HeckeF2 F)

/-- `(⟨a⟩ - 1) A_q Z` for a multiset `Z` of closed points (the divisor of the Hecke obstruction,
`lem:hecke`, for `α = ⟨a⟩ - 1`). -/
noncomputable def sieveDiv {p : ℕ} (a q : ℕ) (Z : Multiset (F.Pt p)) : F.Div p :=
  F.tr (F.dia a) (H.A q (F.divOf Z)) - H.A q (F.divOf Z)

/-- `A_q Z` (the divisor of `lem:hecke` for `α = 1`, used where `J₁(p)(ℚ)` is finite). -/
noncomputable def aDiv {p : ℕ} (q : ℕ) (Z : Multiset (F.Pt p)) : F.Div p := H.A q (F.divOf Z)

/-- `α A_q Z` for `α = ∑ c ⟨a⟩^e ∈ ℤ[Δ(p)]`, given as the list of pairs `(c, e)`. -/
noncomputable def alphaDiv {p : ℕ} (a : ℕ) (α : List (ℤ × ℕ)) (q : ℕ) (Z : Multiset (F.Pt p)) :
    F.Div p :=
  (α.map fun ce => ce.1 • F.tr ((F.dia a)^[ce.2]) (H.A q (F.divOf Z))).sum

/-- `A_q Z` is `α A_q Z` for `α = 1`. -/
lemma aDiv_eq_alphaDiv {p : ℕ} (a q : ℕ) (Z : Multiset (F.Pt p)) :
    H.aDiv q Z = H.alphaDiv a [(1, 0)] q Z := by
  simp [aDiv, alphaDiv, F2Model.tr_id]

/-- `(⟨a⟩ - 1) A_q Z` is `α A_q Z` for `α = σ - 1`, `σ = ⟨a⟩`. -/
lemma sieveDiv_eq_alphaDiv {p : ℕ} (a q : ℕ) (Z : Multiset (F.Pt p)) :
    H.sieveDiv a q Z = H.alphaDiv a [(1, 1), (-1, 0)] q Z := by
  simp [sieveDiv, alphaDiv, F2Model.tr_id, sub_eq_add_neg]

end HeckeF2

/-- The facts about the diamond action on `X₁(p)_{𝔽₂}` and its divisors used by the sieve at `p`,
all of category (M) (properties of the actual curve `X₁(p)_{𝔽₂}`: the diamond operators are
automorphisms defined over `𝔽₂`, `Δ(p)` is abelian, the Hecke operators commute with them, and an
automorphism maps principal divisors to principal divisors). They are stated for one prime `p` and
one generator `σ = ⟨r⟩`; `period` is the order `#Δ(p) = (p-1)/2` of `σ`. -/
structure HeckeEquiv (F : F2Model) (H : HeckeF2 F) (p r period : ℕ) : Prop where
  /-- (M) `⟨r⟩` preserves the degree of a closed point -/
  deg_dia : ∀ y : F.Pt p, F.deg (F.dia r y) = F.deg y
  /-- (M) `⟨r⟩` preserves the kind of a closed point -/
  kind_dia : ∀ y : F.Pt p, F.kind (F.dia r y) = F.kind y
  /-- (M) `⟨r⟩` has order dividing `period` on closed points (`σ^{#Δ(p)} = 1`) -/
  dia_period : ∀ y : F.Pt p, (F.dia r)^[period] y = y
  /-- (M) `A_q` commutes with `⟨r⟩` on divisors -/
  A_dia : ∀ (q : ℕ) (B : F.Div p), H.A q (F.tr (F.dia r) B) = F.tr (F.dia r) (H.A q B)
  /-- (M) the push-forward along the automorphism `⟨r⟩` of a principal divisor is principal, and
  conversely (`⟨r⟩` is an automorphism of `X₁(p)_{𝔽₂}`) -/
  principal_dia : ∀ B : F.Div p, H.Principal (F.tr (F.dia r) B) ↔ H.Principal B

namespace HeckeEquiv

variable {F : F2Model} {H : HeckeF2 F} {p r period : ℕ} (E : HeckeEquiv F H p r period)
include E

lemma deg_iter (k : ℕ) (y : F.Pt p) : F.deg ((F.dia r)^[k] y) = F.deg y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, E.deg_dia]

lemma kind_iter (k : ℕ) (y : F.Pt p) : F.kind ((F.dia r)^[k] y) = F.kind y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, E.kind_dia]

omit E in
lemma tr_iter (k : ℕ) (B : F.Div p) :
    F.tr ((F.dia r)^[k]) B = (F.tr (F.dia r))^[k] B := by
  induction k generalizing B with
  | zero => simpa using F2Model.tr_id B
  | succ k ih =>
    rw [Function.iterate_succ, F2Model.tr_comp, ih, Function.iterate_succ_apply]

lemma A_iter (q k : ℕ) (B : F.Div p) :
    H.A q (F.tr ((F.dia r)^[k]) B) = F.tr ((F.dia r)^[k]) (H.A q B) := by
  rw [tr_iter, tr_iter]
  induction k generalizing B with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', E.A_dia, ih]

lemma principal_iter (k : ℕ) (B : F.Div p) :
    H.Principal (F.tr ((F.dia r)^[k]) B) ↔ H.Principal B := by
  rw [tr_iter]
  induction k generalizing B with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, E.principal_dia]

/-- The sieve divisor is `Δ(p)`-equivariant: `(⟨r⟩ - 1) A_q (σ^k Z) = σ^k ((⟨r⟩ - 1) A_q Z)`. -/
lemma sieveDiv_iter (q k : ℕ) (Z : Multiset (F.Pt p)) :
    H.sieveDiv r q (Z.map ((F.dia r)^[k])) = F.tr ((F.dia r)^[k]) (H.sieveDiv r q Z) := by
  unfold HeckeF2.sieveDiv
  rw [F2Model.divOf_map, E.A_iter, map_sub, ← F2Model.tr_comp, ← F2Model.tr_comp,
    (Function.Commute.iterate_self (F.dia r) k).comp_eq]

/-- Non-principality of the sieve divisor is invariant under `Δ(p)`. -/
lemma not_principal_iter (q k : ℕ) (Z : Multiset (F.Pt p)) :
    ¬ H.Principal (H.sieveDiv r q (Z.map ((F.dia r)^[k]))) ↔ ¬ H.Principal (H.sieveDiv r q Z) := by
  rw [E.sieveDiv_iter, E.principal_iter]

lemma iter_mod (k : ℕ) (y : F.Pt p) : (F.dia r)^[k] y = (F.dia r)^[k % period] y := by
  conv_lhs => rw [← Nat.mod_add_div k period]
  rw [Function.iterate_add_apply]
  congr 1
  induction k / period with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, E.dia_period, ih]

end HeckeEquiv

end Paper57.Stage2.Sieve
