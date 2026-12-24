import Paper57.Stage2.FI.Core

/-!
# Paper 57, Stage 3, track B: the remark after `lem:fi` (`FIMono`)

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, the paragraph after `lem:fi`:

> Note that if `f` is a formal immersion at `x̄`, then it is a formal immersion at every effective
> `x̄' ≤ x̄`, so a computation in degree `d` covers all the cuspidal reductions in smaller degrees.

The Stage 2 field `FIMono FD` (`Stage2/FI/Core.lean`, (O)) is proved here (`fiMono_of`) from
`FIMonoInputs FD`: the restriction maps `r_x̄ : V → W_x̄`, where
`V = ∑ t_i^* H⁰(J_{𝔽₂}, Ω¹)` and `W_x̄ = H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)`, and the maps
`W_x̄ → W_x̄'` for `x̄' ≤ x̄` (data), with the (M) facts:
* `formalImm_iff`: `FormalImm p k x̄` is the surjectivity of `r_x̄` (the definition in the docstring
  of `FIData.FormalImm`, the criterion of `[DKSS, Proposition 5.3]`);
* `res_surj`: `W_x̄ → W_x̄'` is surjective (`x̄' ⊆ x̄` is a closed subscheme, so
  `𝒪_x̄ → 𝒪_x̄'` is surjective, and `Ω¹` is locally free);
* `res_comp`: `r_x̄'` is `r_x̄` followed by `W_x̄ → W_x̄'` (restriction of sections is transitive).

Then `r_x̄'` is a composition of surjections.
-/

namespace Paper57.Stage3.Lemmas.FIMonoB

open Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.FI

/-- The restriction maps of the formal-immersion criterion. -/
structure FIMonoData {X : X1Model} {F : F2Model} (FD : FIData X F) : Type 1 where
  /-- `V = ∑ t_i^* H⁰(J_{𝔽₂}, Ω¹)` for the key `k` at `p` -/
  V : ℕ → ℕ → Type
  /-- `W_x̄ = H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)` on `(X_H)_{𝔽₂}` -/
  W : (p k : ℕ) → Multiset (FD.Pt p k) → Type
  /-- the restriction `r_x̄ : V → W_x̄` -/
  r : {p k : ℕ} → (x : Multiset (FD.Pt p k)) → V p k → W p k x
  /-- the restriction `W_x̄ → W_x̄'` for `x̄' ≤ x̄` -/
  res : {p k : ℕ} → (x x' : Multiset (FD.Pt p k)) → x' ≤ x → W p k x → W p k x'

/-- The (M) facts about the restriction maps. -/
structure FIMonoInputs {X : X1Model} {F : F2Model} (FD : FIData X F) : Type 1 where
  /-- the data -/
  D : FIMonoData FD
  /-- (M) `FormalImm p k x̄` means that `r_x̄` is surjective (the docstring of `FIData.FormalImm`;
  `[DKSS, Proposition 5.3]`) -/
  formalImm_iff : ∀ {p k : ℕ} (x : Multiset (FD.Pt p k)),
    FD.FormalImm p k x ↔ Function.Surjective (D.r x)
  /-- (M) for `x̄' ≤ x̄`, `H⁰(Ω¹ ⊗ 𝒪_x̄) → H⁰(Ω¹ ⊗ 𝒪_x̄')` is surjective -/
  res_surj : ∀ {p k : ℕ} (x x' : Multiset (FD.Pt p k)) (h : x' ≤ x),
    Function.Surjective (D.res x x' h)
  /-- (M) restriction is transitive: `r_x̄' = (W_x̄ → W_x̄') ∘ r_x̄` -/
  res_comp : ∀ {p k : ℕ} (x x' : Multiset (FD.Pt p k)) (h : x' ≤ x) (v : D.V p k),
    D.r x' v = D.res x x' h (D.r x v)

/-- **The Stage 2 field `FIMono FD`** (the remark after `lem:fi`). -/
theorem fiMono_of {X : X1Model} {F : F2Model} {FD : FIData X F} (I : FIMonoInputs FD) :
    FIMono FD := by
  intro p k x x' hx hle
  rw [I.formalImm_iff] at hx ⊢
  intro w'
  obtain ⟨w, rfl⟩ := I.res_surj x x' hle w'
  obtain ⟨v, rfl⟩ := hx w
  exact ⟨v, I.res_comp x x' hle v⟩

end Paper57.Stage3.Lemmas.FIMonoB
