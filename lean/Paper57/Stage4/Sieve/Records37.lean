import Paper57.Stage4.Sieve.Link
import Paper57.Stage4.Sieve.L37.Data
import Paper57.Stage2.Sieve.Sieve37

/-!
# Paper 57, Stage 4, track S: the sieve records at `37` from `lem:mult` certificates

Paper: `sections/05_local.tex` (`prop:sieve`, Table 7 rows at `37`), `lem:mult`
(`sections/02_notation.tex:125-133`). Replaces the (F) + (M) record `Records37` of Stage 2
(`Stage2/Sieve/Sieve37.lean`; field `records37` of `Stage3.Final` / `Stage4.Final4`).

The archive (`audit11/full37/`, regenerated in a temporary directory, identical
matrices) tests, for each of the 21 ordinary census sources `i ∉ {1, 5, 12, 13}` (source `4` is
`SS₉`), the divisor `(σ - 1) A₃ x_i` with `σ` the archive's diamond operator (`DiamondRoot = 2`), by
`lem:mult` with `𝓛 = 𝓜 = 2K` (`n = 117 = 3g - 3`, `g = 40`; products in `N = 273 = 7g - 7`
coordinates). The certificates are `L37.certs` (`L37/Src*.lean`, kernel checks `L37.certs_check`).

`Sieve37Inputs` ((M); `ring` and `ident` carry computed (F) data that Lean does not check, review S; one (F)):
* `link`: `PrincipalLink` (the meaning of `Principal`);
* `ring`: `SectionRing` for the archive's basis `s` of `H⁰(X₁(37)_{𝔽₂}, 2K)` (quadratic monomials in a
  saturated basis of weight-2 cusp forms mod 2) and its product basis `p` (`L37.T`);
* `ident`: for each certificate, `MultIdent` for `(⟨a⟩ - 1) A₃ x_i` with some `a` prime to `37`
  (`a = 2` or `a = 19 = 2⁻¹ mod 37` according to the convention of the archive's `DiamondMatrix`;
  the identification is stated existentially, which is weaker than fixing `a`);
* `rep4_ss`: (F) source `4` is not ordinary (`audit11/sources37.m:41`, flag `false`;
  `Level37Data`: `4 = SS₉`).

`records37_of` derives `Records37` from these inputs and the existing inputs `F2Equiv` (`equiv`) and
`F2DiaLink` (`fdia`) of the Stage 3 endpoint (for the orbit translates).

**Formally weaker?** `Sieve37Inputs` is not a restatement of the record: it contains no
non-principality statement. Its (M) content is (i) the meaning of `Principal`, (ii) the
multiplication table of the archive's basis (a statement about q-expansions and the Sturm bound),
(iii) per source, the image of the sieve divisor as `U - V` and the jets of the basis along `U` and
`V`. `lem:mult`, the linear algebra (vanishing of `F`, `H` along `U`, the quotient modulo
`F · H⁰(X, 𝓜)`, the matrix) and the rank are proved, the last two by kernel computation.
-/

namespace Paper57.Stage4.Sieve

open TauCeti Paper57.Stage2.Sieve Paper57.Stage2.Sieve.Level37

/-- (M), (F) The inputs of the sieve certificates at `37`. -/
structure Sieve37Inputs (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 37) : Type 1 where
  /-- the function field of `X₁(37)_{𝔽₂}` -/
  K : Type
  [instField : Field K]
  [instAlg : Algebra (ZMod 2) K]
  /-- (E)+(M) `K` is an algebraic function field over `𝔽₂` -/
  hK : IsFunctionField (ZMod 2) K
  /-- the places of `K` corresponding to the closed points of the Stage 2 model -/
  pt : F.Pt 37 → Place (ZMod 2) K
  /-- (M) the meaning of `Principal` at `37` -/
  link : PrincipalLink F H 37 K hK pt
  /-- the divisor of the line bundle `2K` (twice a canonical divisor) -/
  A : Divisor (ZMod 2) K
  /-- the archive's basis of `H⁰(X₁(37)_{𝔽₂}, 2K)` (`s i` for `i < 117`) -/
  s : ℕ → K
  /-- the archive's product basis in `H⁰(X₁(37)_{𝔽₂}, 4K)` (`p k` for `k < 273`) -/
  p : ℕ → K
  /-- (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L37.T`, recomputed by
  `scripts/stage4/S/full_sieve_export.py 37` from the regenerated `units_data.m`; archive function
  `tensor` of `audit11/full_sieve.py`, Sturm bound `456 < 1300`) -/
  ring : SectionRing A L37.n L37.N L37.T s p
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `(⟨a⟩ - 1) A₃ x_i` for its source `i`
  (`audit11/full37/sieve.json`, entries `positive_support`, `negative_support`, `F`, `H`;
  evaluation rows recomputed by `full_sieve_export.py`) -/
  ident : ∀ e ∈ L37.certs, ∃ a, Nat.Coprime a 37 ∧
    MultIdent pt A L37.n s (H.sieveDiv a 3 {rep e.1}) e.2
  /-- (F) source `4` is the supersingular point `SS₉` (`audit11/sources37.m:41`: ordinary flag
  `false`; `audit11/certify_audit.py:56`) -/
  rep4_ss : F.kind (rep 4) ≠ FKind.ordinary

attribute [instance] Sieve37Inputs.instField Sieve37Inputs.instAlg

lemma L37.mem_sources (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 26) :
    i ∈ L37.sources ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 13 := by
  interval_cases i <;> simp [L37.sources]

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- **The records at `37` from the certificates** (replaces the (F) + (M) field `records37`). -/
theorem records37_of {F : F2Model} {H : HeckeF2 F} {rep : ℕ → F.Pt 37}
    (I : Sieve37Inputs F H rep) (E : F2Equiv F H) (DL : F2DiaLink F) : Records37 F H rep := by
  refine ⟨fun y hy hc _ h1 h5 h12 h13 => ?_⟩
  have hp : Nat.Prime 37 := by norm_num
  obtain ⟨i, hi1, hi2, b, hb, rfl⟩ := hc
  have hb' : ¬ 37 ∣ b := (Nat.Prime.coprime_iff_not_dvd hp).1 hb.symm
  rcases L37.mem_sources i hi1 hi2 with hs | rfl | rfl | rfl | rfl | rfl
  · rw [← L37.sources_eq] at hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ha, hid⟩ := I.ident e he
    have ha' : ¬ 37 ∣ a := (Nat.Prime.coprime_iff_not_dvd hp).1 ha.symm
    refine ⟨a, ha, not_principal_sieveDiv_dia E DL hp (by norm_num) 3 ha' hb' _ ?_⟩
    exact not_principal_of_ident I.link I.ring hid (L37.certs_check e he)
  · exact absurd ⟨b, hb, rfl⟩ h1
  · exact absurd (by rw [E.kind_dia hp (by norm_num) b hb' (rep 4)] at hy; exact hy) I.rep4_ss
  · exact absurd ⟨b, hb, rfl⟩ h5
  · exact absurd ⟨b, hb, rfl⟩ h12
  · exact absurd ⟨b, hb, rfl⟩ h13

end Paper57.Stage4.Sieve
