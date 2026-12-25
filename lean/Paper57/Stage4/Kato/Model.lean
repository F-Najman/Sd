import Paper57.Stage3.Kato.Hecke

/-!
# Paper 57, Stage 4, track K: one Kato input on the newform decomposition of `J₁(p)`

Manuscript the manuscript source (b887569), `sections/02_notation.tex`, `lem:finite` and its proof: up to
isogeny over `ℚ`, `J_H` is the product of the abelian varieties `A_f` attached to the Galois orbits of
newforms `f` of weight `2` and level `p` whose character is trivial on `H`; `Δ(p)` acts on `A_f`
through the character of `f`; `A_f(ℚ)` is finite when `L(f, 1) ≠ 0` (Kato `[kato, Corollary 14.3]`).

After Stage 3, Kato's theorem entered as separate inputs on unlinked data: the core's
`lem_finite_gen` (Stage 2 `LemFiniteGen`, `H` trivial), `J1_finite` (`[DKSS, Proposition 3.1]`),
track J's `KatoInputs.finite2` on A4's `FIData` (`Stage3/Kato/Hecke.lean`) and track F's route
`π_*π^* = 9` with the new (E) input `tors9` for `J_Y` (`Stage3/Leaves/FiniteY73.lean`). Here:

* `NewformData P` (abstract data over the core's divisor classes `P : X1Pic X`): the Galois orbits
  `Orb p` of newforms of weight `2` and level `p`, a character `chi f` of each orbit, the predicate
  `Lzero f` (`L(f, 1) = 0`), the groups `MW f = A_f(ℚ)` and the projections
  `proj f : Pic(X₁(p)) → A_f(ℚ)` (the quotient map `J₁(p) → A_f` on classes of degree `0`);
* `KatoModel P IsStrange N`: one (E) field `kato` (Kato), the (M) isogeny decomposition `decomp` of
  `J₁(p)` and the (M) action of the diamond operators on it (`dia_J`, `dia_proj`), and the (M,
  definition) link `lzero_char` of `Lzero` with the core's `IsStrange` (`[DSt, Definition 5.1]`);
* `KatoCore4 P IsStrange`: the data, the model, and the (F) record `J1_rec` (the newforms with
  trivial character of level `41, 47, 59, 71` have `L(f, 1) ≠ 0`).

Derived (each exactly the type of the Stage 2/3 core field): `lemFiniteGen_of` (the core's
`lem_finite_gen : LemFiniteGen P IsStrange`), `J1_finite_of` (the core's
`J1_finite : ∀ p ∈ [41, 47, 59, 71], (P.J p).Finite`). The finiteness argument is the generic
`finite_of_proj`: a set `S ⊆ J` whose images under finitely many projections with finite joint kernel
on `J` are finite is finite.
-/

namespace Paper57.Stage4.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Global

/-! ## The finiteness lemma -/

/-- Let `ψ = (ψ_i)_{i ∈ ι}`, `ι` finite, have finite joint kernel on a set `J` closed under
subtraction. If `S ⊆ J` and every `ψ_i(S)` is finite, then `S` is finite (the fibres of `ψ` on `J` are
cosets of the kernel). -/
theorem finite_of_proj {A ι : Type*} [AddCommGroup A] [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] (ψ : ∀ i, A →+ M i) {J : Set A}
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a - b ∈ J) (hK : {c | c ∈ J ∧ ∀ i, ψ i c = 0}.Finite)
    {S : Set A} (hSJ : S ⊆ J) (hS : ∀ i, (ψ i '' S).Finite) : S.Finite := by
  classical
  let Φ : A → ∀ i, M i := fun c i => ψ i c
  have hT : (Set.pi Set.univ fun i => ψ i '' S).Finite := Set.Finite.pi fun i => hS i
  have hfib : ∀ t : ∀ i, M i, {c | c ∈ S ∧ Φ c = t}.Finite := by
    intro t
    by_cases hne : ∃ c₀, c₀ ∈ S ∧ Φ c₀ = t
    · obtain ⟨c₀, hc₀S, hc₀⟩ := hne
      refine (hK.image fun k => k + c₀).subset ?_
      rintro c ⟨hcS, hc⟩
      refine ⟨c - c₀, ⟨hJ c (hSJ hcS) c₀ (hSJ hc₀S), fun i => ?_⟩, sub_add_cancel c c₀⟩
      have h1 : ψ i c = ψ i c₀ := congrFun (hc.trans hc₀.symm) i
      rw [map_sub, h1, sub_self]
    · exact Set.finite_empty.subset fun c hc => hne ⟨c, hc⟩
  refine (hT.biUnion fun t _ => hfib t).subset ?_
  intro c hc
  have hmem : Φ c ∈ Set.pi Set.univ fun i => ψ i '' S := fun i _ => ⟨c, hc, rfl⟩
  exact Set.mem_biUnion hmem ⟨hc, rfl⟩

/-- `J₁(p)(ℚ)` (core) is closed under subtraction. -/
theorem J_sub_mem {X : X1Model} (P : X1Pic X) (p : ℕ) :
    ∀ a ∈ P.J p, ∀ b ∈ P.J p, a - b ∈ P.J p := fun a ha b hb => by
  change P.pdeg p (a - b) = 0
  rw [map_sub, show P.pdeg p a = 0 from ha, show P.pdeg p b = 0 from hb, sub_self]

/-- `χ(α) = ∑ c_a` for the trivial character, if `α` is supported on classes prime to `p`. -/
theorem charEval_one {p : ℕ} [Fact p.Prime] (α : ℕ →₀ ℤ) (hsupp : ∀ a ∈ α.support, ¬ p ∣ a) :
    charEval (1 : DirichletCharacter ℂ p) α = ((α.sum fun _ n => n : ℤ) : ℂ) := by
  unfold charEval
  rw [Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hu : IsUnit ((a : ℕ) : ZMod p) :=
    isUnit_iff_ne_zero.mpr (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hsupp a ha)
  rw [MulChar.one_apply hu, mul_one]

/-! ## The data and the model -/

variable {X : X1Model}

/-- Abstract data over the core's divisor classes `P`: the newform decomposition of `J₁(p)`.
`Orb p` stands for the set of Galois orbits of newforms of weight `2` and level `p` (all characters;
at prime level every cusp form of weight `2` is new, so these give all of `J₁(p)`); `chi f` for the
character of a newform in the orbit `f` (one complex embedding of the Galois orbit of characters);
`Lzero f` for `L(A_f, 1) = 0`, i.e. `L(g, 1) = 0` for the newforms `g` of the orbit (for one `g` iff for
all, by the algebraicity of `L(g, 1)/Ω` (Shimura), UNVERIFIED in a local copy); `MW f` for `A_f(ℚ)`;
`proj f` for the quotient map `J₁(p) → A_f` of Shimura's construction `A_f = J₁(p)/I_f J₁(p)`, on the
classes of degree `0` (its values on the other classes are not used). -/
structure NewformData (P : X1Pic X) : Type 1 where
  /-- the Galois orbits of newforms of weight `2` and level `p` -/
  Orb : ℕ → Type
  /-- the character of (a newform in) the orbit -/
  chi : {p : ℕ} → Orb p → DirichletCharacter ℂ p
  /-- `L(f, 1) = 0` -/
  Lzero : {p : ℕ} → Orb p → Prop
  /-- `A_f(ℚ)` -/
  MW : {p : ℕ} → Orb p → Type
  [grpMW : ∀ {p : ℕ} (f : Orb p), AddCommGroup (MW f)]
  /-- the projection `J₁(p)(ℚ) → A_f(ℚ)` (on the core's `Pic p`; only classes of degree `0` enter) -/
  proj : {p : ℕ} → (f : Orb p) → P.Pic p →+ MW f

attribute [instance] NewformData.grpMW

/-- The one external theorem and the model facts on the newform decomposition of `J₁(p)`, at every
prime `p ≥ 5`, over the core's `P` and `IsStrange`. Categories: (E) external theorem, (M) model
comparison. -/
structure KatoModel (P : X1Pic X) (IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop)
    (N : NewformData P) : Prop where
  /-- (M) there are finitely many Galois orbits of newforms of weight `2` and level `p`
  (`S₂(Γ₁(p))` is finite-dimensional) -/
  orb_finite : ∀ p, p.Prime → 5 ≤ p → Finite (N.Orb p)
  /-- (E) Kato `[kato, Corollary 14.3 (2)]` (Astérisque 295 (2004), p. 235: for an abelian variety `A`
  over `ℚ` which is a quotient of `J₁(N)`, a finite abelian `K/ℚ` and a character `χ` of `Gal(K/ℚ)` with
  `L(A, χ, 1) ≠ 0`, the `χ`-part of `A(K)` is finite), with `K = ℚ`, `χ = 1`, `A = A_f`: if
  `L(f, 1) ≠ 0` then `A_f(ℚ)` is finite. This is
  the only appeal to Kato in Stage 4's finiteness inputs. -/
  kato : ∀ p, p.Prime → 5 ≤ p → ∀ f : N.Orb p, ¬ N.Lzero f → Finite (N.MW f)
  /-- (E)/(M) the isogeny decomposition `J₁(p) ∼ ∏_f A_f` over `ℚ` (proof of `lem:finite`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K): the map
  `(proj f)_f : J₁(p)(ℚ) → ∏_f A_f(ℚ)` is induced by an isogeny, so its kernel (the `ℚ`-points of a
  finite group scheme) is finite. `P.J p` is `J₁(p)(ℚ)`, as `X₁(p)` has a rational point. -/
  decomp : ∀ p, p.Prime → 5 ≤ p → {c | c ∈ P.J p ∧ ∀ f : N.Orb p, N.proj f c = 0}.Finite
  /-- (M) `⟨a⟩` (`p ∤ a`) is an automorphism of `X₁(p)` over `ℚ`, so it preserves `J₁(p)(ℚ)` -/
  dia_J : ∀ p, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ c ∈ P.J p, P.diaP p a c ∈ P.J p
  /-- (E)/(M) `Δ(p)` acts on `A_f` through the character of `f` (proof of `lem:finite`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K), and the
  projection to `A_f` is Hecke-equivariant: `proj f ∘ α = χ_f(α) · proj f` for `α ∈ ℤ[Δ(p)]`, where
  `χ_f(α) ∈ K_f ⊆ End⁰(A_f)`; if `χ(α) = 0` for the embedding `chi f` of `χ_f`, then `χ_f(α) = 0` in the
  field `K_f`, so `proj f ∘ α = 0` on `J₁(p)(ℚ)`. Only for `α` supported on classes prime to `p`. -/
  dia_proj : ∀ p, p.Prime → 5 ≤ p → ∀ (f : N.Orb p) (α : ℕ →₀ ℤ), (∀ a ∈ α.support, ¬ p ∣ a) →
    charEval (N.chi f) α = 0 → ∀ c ∈ P.J p, N.proj f (P.act p α c) = 0
  /-- (M, definition) `[DSt, Definition 5.1]`: a non-trivial (even) character `χ` modulo `p` is
  strange if some newform of weight `2`, level `p` and character `χ` has `L(f, 1) = 0`; so the
  character of an orbit with `L(f, 1) = 0` is trivial or strange (with the Galois invariance of the
  vanishing, see `NewformData`). This is the meaning of the core's abstract `IsStrange`. -/
  lzero_char : ∀ p, p.Prime → 5 ≤ p → ∀ f : N.Orb p, N.Lzero f →
    N.chi f = 1 ∨ IsStrange p (N.chi f)

/-- The core's Kato input in Stage 4: the newform data, the model, and the (F) record behind
`J1_finite`. Replaces the core fields `lem_finite_gen` and `J1_finite` (`Stage3/Final.lean`,
`Core4`). Categories: data, (E)+(M) (`KatoModel`), (F). -/
structure KatoCore4 (P : X1Pic X) (IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop) :
    Type 1 where
  /-- Abstract data: the newform decomposition of `J₁(p)` (see `NewformData`) -/
  N : NewformData P
  /-- (E) Kato `[kato, Corollary 14.3]` once, with (M) the isogeny decomposition of `J₁(p)` and the
  diamond action on it, and (M, definition) the meaning of `IsStrange` (`KatoModel`) -/
  model : KatoModel P IsStrange N
  /-- (F) at `p ∈ {41, 47, 59, 71}` the newforms of weight `2` and level `p` with trivial character
  have `L(f, 1) ≠ 0`. Computation: the archive's `degree09/common/winding_probe.m` (sha256
  `46f61f69c8ddbdda0bb734d43d4ff9a1e9490381364da1cd9d19875ad6f8cd01`, archive `Sd` 93f8f91), rerun
  unchanged with Magma V2.30-1 by `scripts/stage4/K/run_winding.sh`: for every even character `χ`
  modulo `p` the winding submodule (the Hecke span of the winding element, which is the part with
  `L(f, 1) ≠ 0`) of the cuspidal sign-`1` modular symbols of weight `2` and character `χ` is the whole
  space; for `χ = 1` `logs/stage4/K/winding_{41,47,59,71}.log` line 1
  (`WINDING N=41 order=1 conductor=1 relative_dimension=3 winding_dimension=3`, and `4 = 4`, `5 = 5`,
  `6 = 6` at `47, 59, 71`, the genera of `X₀(p)`), and `bad_orders=[]` for all characters (line
  `WINDING_FINAL`, `total_dimension = genus = 51, 70, 117, 176`). Independent cross-check (not part of
  the record): the LMFDB lists `15` newform orbits at these levels, all of analytic rank `0`, with
  dimensions adding up to the genus (`scripts/stage4/K/lmfdb_crosscheck.py`,
  `logs/stage4/K/lmfdb_crosscheck.log`, `LMFDB_CROSSCHECK PASS`). The other characters are not needed
  here: `41, 47, 59, 71` are not strange (`strange_orders`), so their orbits have `L(f, 1) ≠ 0` by
  `lzero_char`. The paper cites `[DKSS, Proposition 3.1]` (p. 279 of the local copy
  `DKSS.pdf`: "This is [Conrad et al. 2003, Proposition 6.2.1]", the
  rank-zero primes; CES, a computation of the same kind with Kato's theorem, is UNVERIFIED in a local
  copy). Positive controls (after review K): the same script reports the characters with `L(f, 1) = 0` at
  `37` (`bad_orders=[ 1 ]`), `43` (`[ 1 ]`) and `61` (`[ 1, 6 ]`, the strange character of order `6`)
  (`logs/stage4/K/winding_{37,43,61}.log`). -/
  J1_rec : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ f : N.Orb p, N.chi f = 1 → ¬ N.Lzero f

/-! ## `lem:finite` for `H` trivial (the core's `lem_finite_gen`) -/

/-- `α J₁(p)(ℚ) ⊆ J₁(p)(ℚ)` for `α ∈ ℤ[Δ(p)]` supported on classes prime to `p`. -/
theorem act_mem_J {P : X1Pic X} {p : ℕ} (hJ : ∀ a, ¬ p ∣ a → ∀ c ∈ P.J p, P.diaP p a c ∈ P.J p)
    {α : ℕ →₀ ℤ} (hsupp : ∀ a ∈ α.support, ¬ p ∣ a) {c : P.Pic p} (hc : c ∈ P.J p) :
    P.act p α c ∈ P.J p := by
  change P.pdeg p (α.sum fun a n => n • P.diaP p a c) = 0
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [map_zsmul, show P.pdeg p (P.diaP p a c) = 0 from hJ a (hsupp a ha) c hc, smul_zero]

/-- **The core's `lem_finite_gen`** (exactly the type of `Core4.lem_finite_gen`) from `KatoModel`:
the paper's proof of the first statement of `lem:finite` for `H` trivial. For `α` killing the trivial
and the strange characters, `proj f (αc) = 0` for every orbit with `L(f, 1) = 0` (its character is
trivial or strange), and `A_f(ℚ)` is finite for the others (Kato); the decomposition has finite
kernel, so `α J₁(p)(ℚ)` is finite. -/
theorem lemFiniteGen_of {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    {N : NewformData P} (M : KatoModel P IsStrange N) : LemFiniteGen P IsStrange := by
  intro p hp h5 α hsupp hsum hchar
  have := M.orb_finite p hp h5
  have : Fact p.Prime := ⟨hp⟩
  refine finite_of_proj (fun f : N.Orb p => N.proj f) (J_sub_mem P p) (M.decomp p hp h5) ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact act_mem_J (M.dia_J p hp h5) hsupp hc
  · intro f
    by_cases hf : N.Lzero f
    · refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hzero : charEval (N.chi f) α = 0 := by
        rcases M.lzero_char p hp h5 f hf with h1 | hs
        · rw [h1, charEval_one α hsupp, hsum, Int.cast_zero]
        · exact hchar _ hs
      exact M.dia_proj p hp h5 f α hsupp hzero c hc
    · have := M.kato p hp h5 f hf
      exact Set.toFinite _

/-- `KatoCore4.lem_finite_gen`: the core field from the Stage 4 input. -/
theorem KatoCore4.lem_finite_gen {P : X1Pic X}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (K : KatoCore4 P IsStrange) :
    LemFiniteGen P IsStrange :=
  lemFiniteGen_of K.model

/-! ## `J₁(p)(ℚ)` finite for `p ∈ {41, 47, 59, 71}` (the core's `J1_finite`) -/

theorem rankZero_facts {p : ℕ} (hp : p ∈ ([41, 47, 59, 71] : List ℕ)) :
    p.Prime ∧ 5 ≤ p ∧ p < 10 ^ 5 ∧ (strangeRaw.lookup p).getD [] = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by decide⟩

/-- **`J₁(p)(ℚ)` finite at `p ∈ {41, 47, 59, 71}`** from `KatoModel`, the absence of strange
characters at these primes, and the (F) record: no orbit has `L(f, 1) = 0` (trivial character: the
record; other characters: `p` is not strange, `lzero_char`), so every `A_f(ℚ)` is finite (Kato), and
`J₁(p)(ℚ)` is finite by the decomposition. -/
theorem J1_finite_of {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    {N : NewformData P} (M : KatoModel P IsStrange N)
    (hns : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ χ : DirichletCharacter ℂ p, ¬ IsStrange p χ)
    (hrec : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ f : N.Orb p, N.chi f = 1 → ¬ N.Lzero f) :
    ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (P.J p).Finite := by
  intro p hp
  obtain ⟨hpp, h5, -, -⟩ := rankZero_facts hp
  have := M.orb_finite p hpp h5
  refine finite_of_proj (fun f : N.Orb p => N.proj f) (J_sub_mem P p) (M.decomp p hpp h5)
    subset_rfl fun f => ?_
  have hf : ¬ N.Lzero f := fun hL => by
    rcases M.lzero_char p hpp h5 f hL with h1 | hs
    · exact hrec p hp f h1 hL
    · exact hns p hp _ hs
  have := M.kato p hpp h5 f hf
  exact Set.toFinite _

/-- `41, 47, 59, 71` are not strange, by the core's `strange_orders` (`[DSt, Table 2]`). -/
theorem not_strange_rankZero {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD []) :
    ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ χ : DirichletCharacter ℂ p, ¬ IsStrange p χ := by
  intro p hp χ
  obtain ⟨hpp, -, hlt, hnone⟩ := rankZero_facts hp
  exact Stage3.Kato.not_strange_of_orders hso hpp hlt hnone χ

/-- **The core's `J1_finite`** (exactly the type of `Core4.J1_finite`) from `KatoCore4` and the
core's `strange_orders`. -/
theorem KatoCore4.J1_finite {P : X1Pic X}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (K : KatoCore4 P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD []) :
    ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (P.J p).Finite :=
  J1_finite_of K.model (not_strange_rankZero hso) K.J1_rec

end Paper57.Stage4.Kato
