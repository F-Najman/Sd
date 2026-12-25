import Paper57.Stage4.Kato.Model
import Paper57.Stage3.Lemmas.Y73

/-!
# Paper 57, Stage 4, track K: `lem:finite` for `J_Y`, `Y = X₁(73)/⟨2⟩`, from the common Kato input

The field `Stage3.Lemmas.Y73.Y73Inputs.finite`, `(s - 1)J_Y(ℚ)` finite (`s` induced by `⟨3⟩`), was
derived by track F (`Stage3/Leaves/FiniteY73.lean`, `finite_of`) from the core's `lem_finite_gen`
through `π_*π^* = 9` and a new (E) input `tors9` (`J_Y(ℚ)[9]` finite, Hindry–Silverman), which is not
among the paper's references (Stage 3 review F, S6). Here it is derived as in the paper's proof of
`lem:finite` (`sections/02_notation.tex`), from the isogeny decomposition of `J_Y` and the same Kato
input as the core (`KatoModel`):

* (M) `π^* : Pic(Y) → Pic(X₁(73))` preserves degree `0` and `π^* ∘ s = ⟨3⟩ ∘ π^*`; `s` preserves degree
  `0`;
* (M) `J_Y ∼ ∏ A_f` over the orbits with character trivial on `H = ⟨2⟩` (index `4` in `Δ(73)`, so
  `orderOf χ ∣ 4`), through `proj f ∘ π^*`: finite kernel on `J_Y(ℚ)`.

Then for `c ∈ J_Y(ℚ)` and an orbit with `L(f, 1) = 0`, the character of `f` is trivial (`73` is not
strange: `lzero_char` and `strange_orders`), so `proj f (π^*(s c - c)) = proj f ((⟨3⟩ - ⟨1⟩) π^* c) = 0`
(`dia_proj`); for the other orbits `A_f(ℚ)` is finite (Kato). The decomposition has finite kernel, so
`(s - 1)J_Y(ℚ)` is finite (`finite_of_proj`).
-/

namespace Paper57.Stage4.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage3.Lemmas

/-- The link between `J_Y` (track B's `Y73Data`) and the core's newform decomposition of `J₁(73)`.
Replaces track F's `FiniteY73.Y73FiniteLink` (no `π_*`, no `π_*π^* = 9`, no `tors9`). Categories:
(M) model comparison. -/
structure Y73KatoLink {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} (D : Y73.Y73Data Q2)
    (P : X1Pic X) (N : NewformData P) : Type where
  /-- `π^* : Pic(Y) → Pic(X₁(73))` for `π : X₁(73) → Y` -/
  pb : D.Pic →+ P.Pic 73
  /-- (M) `π^*` maps classes of degree `0` to classes of degree `0` (it multiplies degrees by
  `deg π = 9`; `[Silverman, Proposition II.3.6 (a)]`) -/
  pb_J : ∀ c, D.pdeg c = 0 → P.pdeg 73 (pb c) = 0
  /-- (M) `s ∘ π = π ∘ ⟨3⟩` (`s` is induced by `⟨3⟩`), hence `π^* ∘ s = ⟨3⟩ ∘ π^*` on divisor classes
  (both acting by push-forward of divisors: `π^*(s(y)) = ⟨3⟩(π^* y)` for a point `y`) -/
  pb_s : ∀ c, pb (D.sP c) = P.diaP 73 3 (pb c)
  /-- (M) `s` is an automorphism of `Y` over `ℚ`, so it preserves `J_Y(ℚ)` -/
  s_J : ∀ c, D.pdeg c = 0 → D.pdeg (D.sP c) = 0
  /-- (E)/(M) the isogeny decomposition of `J_Y` (proof of `lem:finite`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K): `J_Y ∼ ∏ A_f` over the orbits
  whose character is trivial on `H = ⟨2⟩` (index `4` in `Δ(73)`, `#H = 9`, `Y73.orders_check`; a
  character is trivial on the preimage of `H`, the subgroup of index `4` of `(ℤ/73ℤ)^×`, iff its order
  divides `4`), the map being `proj f ∘ π^*`; so its kernel on `J_Y(ℚ)` is finite -/
  decomp : {c | D.pdeg c = 0 ∧
    ∀ f : N.Orb 73, orderOf (N.chi f) ∣ 4 → N.proj f (pb c) = 0}.Finite

/-- `(s - 1)J_Y(ℚ)` is finite, from the core's `KatoModel` and `X1PicDia`, the absence of strange
characters modulo `73`, and `Y73KatoLink`. -/
theorem y73_finite_of {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} {D : Y73.Y73Data Q2}
    {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (M : KatoModel P IsStrange N) (hD : X1PicDia P)
    (h73 : ∀ χ : DirichletCharacter ℂ 73, ¬ IsStrange 73 χ)
    (L : Y73KatoLink D P N) :
    ((fun c => D.sP c - c) '' {c | D.pdeg c = 0}).Finite := by
  have hp : (73 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 73 := by norm_num
  have := M.orb_finite 73 hp h5
  have : Fact (73 : ℕ).Prime := ⟨hp⟩
  have hJ : ∀ a ∈ {c : D.Pic | D.pdeg c = 0}, ∀ b ∈ {c : D.Pic | D.pdeg c = 0},
      a - b ∈ {c : D.Pic | D.pdeg c = 0} := fun a ha b hb => by
    change D.pdeg (a - b) = 0
    rw [map_sub, show D.pdeg a = 0 from ha, show D.pdeg b = 0 from hb, sub_self]
  have hK : {c | c ∈ {c : D.Pic | D.pdeg c = 0} ∧
      ∀ f : {f : N.Orb 73 // orderOf (N.chi f) ∣ 4}, ((N.proj f.1).comp L.pb) c = 0}.Finite :=
    L.decomp.subset fun c hc => ⟨hc.1, fun f hf => hc.2 ⟨f, hf⟩⟩
  refine finite_of_proj (fun f : {f : N.Orb 73 // orderOf (N.chi f) ∣ 4} => (N.proj f.1).comp L.pb)
    hJ hK ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    change D.pdeg (D.sP c - c) = 0
    rw [map_sub, L.s_J c hc, show D.pdeg c = 0 from hc, sub_self]
  · intro f
    by_cases hf : N.Lzero f.1
    · -- the character of `f` is trivial, as `73` is not strange
      have h1 : N.chi f.1 = 1 := by
        rcases M.lzero_char 73 hp h5 f.1 hf with h1 | hs
        · exact h1
        · exact absurd hs (h73 _)
      refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hsupp : ∀ a ∈ (Finsupp.single 3 (1 : ℤ) - Finsupp.single 1 1).support, ¬ 73 ∣ a :=
        fun a ha => by
          rcases Finset.mem_insert.mp (support_single_sub 3 ha) with rfl | h
          · norm_num
          · rw [Finset.mem_singleton.mp h]; norm_num
      have hzero : charEval (N.chi f.1) (Finsupp.single 3 (1 : ℤ) - Finsupp.single 1 1) = 0 := by
        rw [h1, charEval_one _ hsupp, coeffSum_sub, coeffSum_single, coeffSum_single, sub_self,
          Int.cast_zero]
      have h := M.dia_proj 73 hp h5 f.1 _ hsupp hzero (L.pb c) (L.pb_J c hc)
      rw [act_single_sub, hD.diaP_one hp h5] at h
      change N.proj f.1 (L.pb (D.sP c - c)) = 0
      rw [map_sub, L.pb_s]
      exact h
    · have := M.kato 73 hp h5 f.1 hf
      exact Set.toFinite _

/-- **The field `Y73.Y73Inputs.finite`** (exactly its type), from the core's `KatoModel`, `X1PicDia`
and `strange_orders` (`73` is not strange, `[DSt, Table 2]`), and `Y73KatoLink`. -/
theorem y73_finite_of_orders {X : X1Model} {G : X1Geom X} {Q2 : X1Quot G} {D : Y73.Y73Data Q2}
    {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (M : KatoModel P IsStrange N) (hD : X1PicDia P)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (L : Y73KatoLink D P N) :
    ((fun c => D.sP c - c) '' {c | D.pdeg c = 0}).Finite :=
  y73_finite_of M hD
    (fun χ => Stage3.Kato.not_strange_of_orders hso (by norm_num) (by norm_num) (by decide) χ) L

end Paper57.Stage4.Kato
