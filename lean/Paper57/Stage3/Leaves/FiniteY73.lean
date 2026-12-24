import Paper57.Stage3.Lemmas.Y73
import Paper57.Stage2.Global.Finite

/-!
# Paper 57, Stage 3, track F: `lem:finite` for `J_Y`, `Y = X₁(73)/⟨2⟩` (`Y73Inputs.finite`)

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, `lem:finite`: "In particular, if
`p` is not strange, then `(h-1)J_H(ℚ)` is finite for every `h ∈ Δ(p)`." Track B assumed the instance
`p = 73`, `H = ⟨2⟩`, `h = ⟨3⟩` as the field `Y73.Y73Inputs.finite` (category (O), with (E)
ingredients). This module derives it (theorem `finite_of`, exactly the field type) from the core's
`lem:finite` for `H` trivial (`LemFiniteGen`, (E) Kato `[kato, Corollary 14.3]`), the core's
`strange_orders` ((E/F) `[DSt, Table 2]`; `73` is not strange, `Y73.not_strange_73` by `decide`),
the core's `X1PicDia` (M), and the (M)/(E) link `Y73FiniteLink` between `J_Y` and `J₁(73)`:

* (M) `π^* : Pic(Y) → Pic(X₁(73))` and `π_* : Pic(X₁(73)) → Pic(Y)` for `π : X₁(73) → Y` over `ℚ`, with
  `π_* π^* = [deg π] = [9]` (`#H = 9`, `Y73.orders_check`), `π^*` preserves degree `0`, and
  `π_* ∘ ⟨3⟩ = s ∘ π_*` (`s` is induced by `⟨3⟩`);
* (E) `J_Y(ℚ)[9]` is finite: `J_Y(ℚ̄)[9] ≅ (ℤ/9)^{2g}` (Hindry–Silverman, *Diophantine Geometry*,
  Theorem A.7.2.7 (ii), p. 125 of the local copy `Hindry, Silverman - Diophantine
  Geometry. An Introduction.pdf`), with (M) `Pic⁰(Y) ↪ J_Y(ℚ)`.

The argument (proved here): for `c ∈ J_Y(ℚ)`, `9(s - 1)c = (s - 1)π_*π^*c = π_*(⟨3⟩ - 1)π^*c`, and
`(⟨3⟩ - 1)J₁(73)(ℚ)` is finite by `lem:finite` for `H` trivial, as `χ(⟨3⟩ - ⟨1⟩) = 0` for the trivial
character and there are no strange characters modulo `73`. So `9 · (s-1)J_Y(ℚ)` is finite, and the
fibres of multiplication by `9` on it are cosets of a subgroup of `J_Y(ℚ)[9]` (a `9`-torsion class
has degree `0`, as `ℤ` is torsion free). This is the paper's proof of `lem:finite` specialised to
`J_Y`, with the isogeny decomposition of `J_Y` replaced by the pullback/pushforward along `π` and the
corresponding statement for `J₁(73)`.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Leaves.FiniteY73

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Lemmas

/-- The link between `J_Y` (track B's `Y73Data`) and `J₁(73)` (the core's `X1Pic`). Categories:
(E) external theorem, (M) model comparison. -/
structure Y73FiniteLink {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (D : Y73.Y73Data Q2)
    (P : X1Pic X) : Type 1 where
  /-- `π^* : Pic(Y) → Pic(X₁(73))` -/
  pb : D.Pic →+ P.Pic 73
  /-- `π_* : Pic(X₁(73)) → Pic(Y)` -/
  pf : P.Pic 73 →+ D.Pic
  /-- (M) `π_* π^* = [deg π]`, `deg π = #H = 9` (`H = ⟨2⟩` has order `9` in `Δ(73)`,
  `Y73.orders_check`; `[Silverman, Proposition II.3.6 (e)]`) -/
  pf_pb : ∀ c, pf (pb c) = 9 • c
  /-- (M) `π^*` maps classes of degree `0` to classes of degree `0` (it multiplies degrees by `9`;
  `[Silverman, Proposition II.3.6 (a)]`) -/
  pb_J : ∀ c, D.pdeg c = 0 → P.pdeg 73 (pb c) = 0
  /-- (M) `s ∘ π = π ∘ ⟨3⟩`, hence `π_* ∘ ⟨3⟩ = s ∘ π_*` on divisor classes -/
  pf_dia : ∀ c, pf (P.diaP 73 3 c) = D.sP (pf c)
  /-- (E; a new input, not among the paper's references: this route via `π_*π^* = 9` differs from the
  paper's proof of `lem:finite`, which uses the isogeny decomposition; Stage 3 review of track F, S6)
  `J_Y(ℚ̄)[9] ≅ (ℤ/9)^{2g}` is finite (Hindry–Silverman, Theorem A.7.2.7 (ii)), with (M)
  `Pic⁰(Y) ↪ J_Y(ℚ)`: the classes of degree `0` over `ℚ` killed by `9` form a finite set -/
  tors9 : {t : D.Pic | D.pdeg t = 0 ∧ 9 • t = 0}.Finite

theorem p73 : (73 : ℕ).Prime := by norm_num

/-- **The field `Y73.Y73Inputs.finite`** (exactly its type): `(s - 1)J_Y(ℚ)` is finite, from the
core's `lem:finite` for `H` trivial (`LemFiniteGen`), `X1PicDia`, `strange_orders` (as in
`Global.GlobalCoreBase`), and `Y73FiniteLink`. -/
theorem finite_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} {D : Y73.Y73Data Q2}
    {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (hD : X1PicDia P) (hL : LemFiniteGen P IsStrange)
    (strange_orders : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (L : Y73FiniteLink D P) :
    ((fun c => D.sP c - c) '' {c | D.pdeg c = 0}).Finite := by
  -- `(⟨3⟩ - 1) J₁(73)(ℚ)` is finite: there are no strange characters modulo `73`
  have hfin : P.DiamondFinite 73 3 := by
    refine diamondFinite_of_gen hD hL p73 (by norm_num) (by norm_num) fun χ hχ => ?_
    have h := (strange_orders 73 p73 (by norm_num) (orderOf χ)).mp ⟨χ, hχ, rfl⟩
    rw [Y73.not_strange_73] at h
    exact absurd h List.not_mem_nil
  have hB := hfin.image L.pf
  set A := (fun c => D.sP c - c) '' {c | D.pdeg c = 0} with hA
  set B := L.pf '' ((fun c => P.diaP 73 3 c - c) '' P.J 73) with hB'
  -- `9 A ⊆ B`
  have h9 : ∀ a ∈ A, 9 • a ∈ B := by
    rintro a ⟨c, hc, rfl⟩
    refine ⟨P.diaP 73 3 (L.pb c) - L.pb c, ⟨L.pb c, L.pb_J c hc, rfl⟩, ?_⟩
    simp only
    rw [map_sub, L.pf_dia, L.pf_pb, smul_sub, map_nsmul]
  -- the fibres of `9 •` are finite
  have hfib : ∀ b, {a : D.Pic | 9 • a = b}.Finite := by
    intro b
    by_cases hne : ∃ a₀ : D.Pic, 9 • a₀ = b
    · obtain ⟨a₀, ha₀⟩ := hne
      refine (L.tors9.image (fun t => t + a₀)).subset ?_
      intro a ha
      refine ⟨a - a₀, ⟨?_, ?_⟩, sub_add_cancel a a₀⟩
      · have h0 : 9 • (a - a₀) = 0 := by
          rw [smul_sub, ha, ha₀, sub_self]
        have h1 : (9 : ℕ) • D.pdeg (a - a₀) = 0 := by rw [← map_nsmul, h0, map_zero]
        rw [nsmul_eq_mul] at h1
        simpa using h1
      · rw [smul_sub, show 9 • a = b from ha, ha₀, sub_self]
    · exact Set.finite_empty.subset fun a h => (hne ⟨a, h⟩).elim
  refine (hB.biUnion fun b _ => hfib b).subset ?_
  intro a ha
  exact Set.mem_biUnion (h9 a ha) rfl

end Paper57.Stage3.Leaves.FiniteY73
