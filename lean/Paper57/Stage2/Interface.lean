import Paper57.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Paper 57, Stage 2: the shared interface for closed points and the trace divisor

Owned by the coordinator. Tracks A (Section 5) and C (Section 4) build on these objects; they add
their own structures (reduction modulo `2`, geometric points, divisor classes, ...) in their own
directories, parameterised by an `X1Model`, and do not redefine the objects below.

Paper: `sections/02_notation.tex`, `\label{sec:trace}`. A witness `w = (K, E, P)` of
`PointOfOrder d p` gives a `K`-point `(E, ±P)` of `Y₁(p)`; its image is a closed point `x` of
`X₁(p)` (over `ℚ`) whose residue field `ℚ(x)` embeds in `K`, so `[ℚ(x) : ℚ]` divides `d`. The
trace divisor is `D = ∑_{σ : K → ℚ̄} σ(E, ±P)`, i.e. `(d / [ℚ(x) : ℚ]) · x` as a divisor on
`X₁(p)` over `ℚ`: effective, of degree `d`, with no cusp in its support.

* `X1Model`: abstract data (mathlib has no modular curves). `Cl p` stands for the closed points of
  `X₁(p)` over `ℚ`, `deg` for `[ℚ(x) : ℚ]`, `IsCusp` for the cusps, `dia a` for the diamond
  operator `⟨a⟩` on closed points, and `pt w` for the closed point of a witness.
* `X1Model.trace`: the trace divisor, *defined* (not assumed) from `pt` and `deg` as the multiset
  with `pt w` repeated `d / deg (pt w)` times.
* `X1Link`: the (M) facts relating `pt` to witnesses that hold for the intended model. From them,
  `trace_deg` proves that the trace divisor has degree `d`.
-/

namespace Paper57.Stage2

/-- Abstract data for the closed points of the curves `X₁(p)` over `ℚ`. -/
structure X1Model : Type 1 where
  /-- the closed points of `X₁(p)` over `ℚ` -/
  Cl : ℕ → Type
  /-- the degree `[ℚ(x) : ℚ]` of a closed point -/
  deg : {p : ℕ} → Cl p → ℕ
  /-- `x` is a cusp -/
  IsCusp : {p : ℕ} → Cl p → Prop
  /-- the diamond operator `⟨a⟩` acting on closed points (for `a` prime to `p`) -/
  dia : {p : ℕ} → ℕ → Cl p → Cl p
  /-- the closed point of `X₁(p)` of a witness `(K, E, P)`: the image of the `K`-point
  `(E, ±P)` of `Y₁(p)` -/
  pt : {d p : ℕ} → PointOfOrder d p → Cl p

namespace X1Model

variable (X : X1Model)

/-- The trace divisor `D` of a witness (`sec:trace`): the closed point `x = pt w` with
multiplicity `d / [ℚ(x) : ℚ]`. -/
def trace {d p : ℕ} (w : PointOfOrder d p) : Multiset (X.Cl p) :=
  Multiset.replicate (d / X.deg (X.pt w)) (X.pt w)

/-- The degree of an effective divisor (a multiset of closed points). -/
def divDeg {p : ℕ} (D : Multiset (X.Cl p)) : ℕ := (D.map X.deg).sum

end X1Model

/-- The facts relating the abstract closed points to witnesses (`sec:trace`), all of category (M):
they hold for the intended model, where `pt w` is the image of `(E, ±P)`. -/
structure X1Link (X : X1Model) : Prop where
  /-- closed points have positive degree -/
  deg_pos : ∀ {p : ℕ} (x : X.Cl p), 0 < X.deg x
  /-- the closed point of a witness is not a cusp (it comes from `Y₁(p)`) -/
  pt_not_cusp : ∀ {d p : ℕ} (w : PointOfOrder d p), ¬ X.IsCusp (X.pt w)
  /-- `ℚ(x) ⊆ K`, so `[ℚ(x) : ℚ]` divides `[K : ℚ] = d` -/
  pt_deg_dvd : ∀ {d p : ℕ} (w : PointOfOrder d p), X.deg (X.pt w) ∣ d

namespace X1Link

variable {X : X1Model} (h : X1Link X)
include h

/-- The trace divisor has degree `d`. -/
theorem trace_deg {d p : ℕ} (w : PointOfOrder d p) : X.divDeg (X.trace w) = d := by
  simp only [X1Model.divDeg, X1Model.trace, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul]
  exact Nat.div_mul_cancel (h.pt_deg_dvd w)

/-- No cusp lies in the support of the trace divisor. -/
theorem trace_not_cusp {d p : ℕ} (w : PointOfOrder d p) :
    ∀ x ∈ X.trace w, ¬ X.IsCusp x := by
  intro x hx
  rw [X1Model.trace, Multiset.mem_replicate] at hx
  rw [hx.2]
  exact h.pt_not_cusp w

end X1Link

end Paper57.Stage2
