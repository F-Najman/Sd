import Paper57.Stage4.Sieve.Pairs
import Paper57.Stage4.Sieve.L43p.Data
import Paper57.Stage4.Sieve.L43.Data
import Paper57.Stage4.Sieve.L43m.Data
import Paper57.Stage3.Unify.Exc
import Paper57.Stage2.Sieve.Sieve43

/-!
# Paper 57, Stage 4, track S: the sieve records at `43` from `lem:mult` certificates

Paper: `sections/05_local.tex` (`prop:sieve`, Table 7 rows at `43`), `lem:mult`
(`sections/02_notation.tex:125-133`). Replaces the (F) fields `single`, `pair8` and `mixed` of
Stage 2's `Records43` (`Stage2/Sieve/Sieve43.lean`; `degree16/independent_rank_checks.json` entries 3, 4,
5: 402, 43 and 7 matrices, not archived) by 402 + 43 + 7 kernel-checked certificates (`L43.certs`,
`L43p.certs`, `L43m.certs`). Only the native-Magma fields `ss7` and `nc7` remain (F).

The certificates come from a **fresh run** of the archive's audit scripts (`audit11/full43/build.m`,
`stage2.m`, `full_sieve.py`, unchanged except for paths) on the archive's census
`degree16/sources43.m` (409 sources, the numbering of `Level43`): `scripts/stage4/S/regen.sh 43 10
degree16/sources43.m d16`. The sieve tests `(σ - 1) A₃ x` (`σ` the archive's diamond operator,
which acts on points as `⟨r⟩⁻¹`, `r = DiamondRoot`) for every ordinary source other than the
exceptions `29, 91, 207, 221` (sources `1, 64, 65` are supersingular), with `𝓛 = 𝓜 = 2K`
(`n = 168 = 3g - 3`, `g = 57`; products in `N = 392 = 7g - 7` coordinates). The mixed sieve
(`degree16/mixed_sieve.py`: `α = σ³ - 1`, sources of degree `8, 9`) is the same run with
`STAGE4_ALPHA='{"3":1,"0":-1}' STAGE4_DEGREES='[8,9]' STAGE4_SUFFIX=_mixed` (7 certificates, no
exception, as in the archive). The pair sieve (`degree16/pair_sieve.py`: `(σ - 1) A₃(x_i + σ^d x_j)`
for the degree-8 sources `i ≤ j` in `{2, 3}`, `d < 21`, `d ≤ 10` if `i = j`) is the same run with
`STAGE4_PAIRS=16 STAGE4_SUFFIX=_pair` (43 certificates, no exception, as in the archive); all pairs are
reduced to these tasks by `Pairs.pair_all` (generator check `gen43`).

* `Records43Rest`: the other two fields of `Records43` (`ss7`, `nc7`), verbatim with their categories.
* `Sieve43Inputs`: `PrincipalLink`, `SectionRing` (table `L43.T`), `MultIdent` for `(⟨a⟩ - 1) A₃ x_i`
  (some `a` prime to `43`) and for `(⟨a⟩³ - 1) A₃ x_i` (`⟨a⟩` of order `21`) for each certified source,
  and the (F) fact that sources `1, 64, 65` are not ordinary.
* `records43_of`: `Records43` from these, `Census43Src`, `F2Equiv` and `F2DiaLink` (inputs of the Stage 3
  endpoint).

**Formally weaker?** As at 37 (`Records37.lean`).
-/

namespace Paper57.Stage4.Sieve

open TauCeti Paper57.Stage2.Sieve Paper57.Stage2.Sieve.Level43

/-- The fields `ss7` and `nc7` of `Records43`, verbatim (with their categories). -/
structure Records43Rest (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 43) : Prop where
  /-- (F, with the `Δ(43)`-symmetry of the three points) one `SS₇`: `(⟨3⟩ - 1) A₃` is not principal
  (`audit11/supersingular43.log`, `a = 3`, `q = 3`; this native Magma check uses
  `DiamondOperator(X,3,·)`, i.e. `⟨3⟩` itself, so no conversion of the operator) -/
  ss7 : ∀ y : F.Pt 43, F.kind y = FKind.supersingular → F.deg y = 7 →
    ¬ H.Principal (H.sieveDiv 3 3 {y})
  /-- (F, with the symmetry and the cusp formula of `lem:torsion` c)) one `NC₇`:
  `(⟨3⟩ - 1) A₃ c = 2(2⟨3⟩c - ⟨9⟩c - c)` is not principal (`degree13/cusp43.log`) -/
  nc7 : ∀ y : F.Pt 43, F.kind y = FKind.nonRatCusp → F.deg y = 7 →
    ¬ H.Principal (H.sieveDiv 3 3 {y})

/-- (M), (F) The inputs of the sieve certificates at `43`. -/
structure Sieve43Inputs (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 43) : Type 1 where
  /-- the function field of `X₁(43)_{𝔽₂}` -/
  K : Type
  [instField : Field K]
  [instAlg : Algebra (ZMod 2) K]
  /-- (E)+(M) `K` is an algebraic function field over `𝔽₂` -/
  hK : IsFunctionField (ZMod 2) K
  /-- the places of `K` corresponding to the closed points of the Stage 2 model -/
  pt : F.Pt 43 → Place (ZMod 2) K
  /-- (M) the meaning of `Principal` at `43` -/
  link : PrincipalLink F H 43 K hK pt
  /-- the divisor of the line bundle `2K` -/
  A : Divisor (ZMod 2) K
  /-- the basis of `H⁰(X₁(43)_{𝔽₂}, 2K)` of the audit scripts (`s i`, `i < 168`) -/
  s : ℕ → K
  /-- the product basis (`p k`, `k < 392`) -/
  p : ℕ → K
  /-- (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L43.T`, `audit11/full_sieve.py`
  function `tensor` on the regenerated `units_data.m`; Sturm bound `616 < 1300`) -/
  ring : SectionRing A L43.n L43.N L43.T s p
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `(⟨a⟩ - 1) A₃ x_i` for its source `i`,
  for some `a` prime to `43` (the archive's `σ = ⟨r⟩⁻¹`; `d16/full43/sieve.json` of the fresh run,
  entries `positive_support`, `negative_support`) -/
  ident : ∀ e ∈ L43.certs, ∃ a, Nat.Coprime a 43 ∧
    MultIdent pt A L43.n s (H.sieveDiv a 3 {rep e.1}) e.2
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each mixed-sieve certificate is the `lem:mult` certificate of `(⟨a⟩³ - 1) A₃ x_i` for its
  source `i`, for some `⟨a⟩` of order `21` in `Δ(43)` (`d16/full43/sieve_mixed.json`) -/
  identm : ∀ e ∈ L43m.certs, ∃ a, Paper57.IsDiamondOrder 43 a 21 ∧
    MultIdent pt A L43.n s (H.alphaDiv a [(1, 3), (-1, 0)] 3 {rep e.1}) e.2
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), for one generator `σ = ⟨a⟩` of `Δ(43)` (the archive's `σ = ⟨r⟩⁻¹`), each pair certificate
  `((i, j, d), C)` is the `lem:mult` certificate of `(σ - 1) A₃ (x_i + σ^d x_j)`
  (`d16/full43/sieve_pair.json`) -/
  identp : ∃ a, Paper57.IsDiamondOrder 43 a 21 ∧ ∀ e ∈ L43p.certs,
    MultIdent pt A L43.n s (H.sieveDiv a 3 {rep e.1.1, (F.dia a)^[e.1.2.2] (rep e.1.2.1)}) e.2
  /-- (F) sources `1, 64, 65` are supersingular (`degree16/sources43.m`: ordinary flag `false`;
  `Level43.ssSrc`) -/
  ss_src : ∀ i ∈ ssSrc, F.kind (rep i) ≠ FKind.ordinary

attribute [instance] Sieve43Inputs.instField Sieve43Inputs.instAlg

lemma L43.mem_sources (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 409) :
    i ∈ L43.sources ∨ i ∈ ssSrc ∨ i = 29 ∨ i = 91 ∨ i = 207 ∨ i = 221 := by
  have hs : L43.sources = (List.range' 1 409).filter
      (fun j => j ∉ ssSrc ∧ j ≠ 29 ∧ j ≠ 91 ∧ j ≠ 207 ∧ j ≠ 221) := by decide +kernel
  by_cases hss : i ∈ ssSrc
  · exact Or.inr (Or.inl hss)
  by_cases h29 : i = 29
  · exact Or.inr (Or.inr (Or.inl h29))
  by_cases h91 : i = 91
  · exact Or.inr (Or.inr (Or.inr (Or.inl h91)))
  by_cases h207 : i = 207
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h207))))
  by_cases h221 : i = 221
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h221))))
  left
  rw [hs, List.mem_filter, List.mem_range'_1]
  exact ⟨⟨by omega, by omega⟩, by simp [hss, h29, h91, h207, h221]⟩

lemma L43m.mem_sources (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 409) (h8 : 8 ≤ srcDeg blocks i)
    (h9 : srcDeg blocks i ≤ 9) : i ∈ L43m.sources := by
  have hs : L43m.sources = List.range' 2 7 := by decide +kernel
  have hc : (List.range' 1 409).all (fun j => !(decide (8 ≤ srcDeg blocks j) && decide (srcDeg blocks j ≤ 9))
      || (decide (2 ≤ j) && decide (j ≤ 8))) = true := by decide +kernel
  rw [List.all_eq_true] at hc
  have := hc i (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at this
  rw [hs, List.mem_range'_1]
  omega

/-- Every residue `0 < c < 43` is `± a₀^n`, `n < 21`, for every generator `a₀` of `Δ(43)`. -/
lemma gen43 : ∀ a0 < 43, Paper57.IsDiamondOrder 43 a0 21 → ∀ c < 43, 0 < c →
    ∃ n < 21, c = a0 ^ n % 43 ∨ c = (43 - 1) * a0 ^ n % 43 := by decide +kernel

lemma L43.deg8 : ∀ i < 410, 1 ≤ i → srcDeg blocks i = 8 → i = 2 ∨ i = 3 := by decide +kernel

lemma L43p.mem : ∀ d < 21, (d ≤ 10 → (2, 2, d) ∈ L43p.sources) ∧ (2, 3, d) ∈ L43p.sources ∧
    (d ≤ 10 → (3, 3, d) ∈ L43p.sources) := by
  have h : (List.range 21).all (fun d => (!decide (d ≤ 10) || L43p.sources.contains (2, 2, d)) &&
      L43p.sources.contains (2, 3, d) && (!decide (d ≤ 10) || L43p.sources.contains (3, 3, d))) = true := by
    decide +kernel
  intro d hd
  have := List.all_eq_true.1 h d (List.mem_range.2 hd)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.contains_iff_mem] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨fun hd2 => h1.resolve_left (by omega), h2, fun hd2 => h3.resolve_left (by omega)⟩

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- **`Records43` from the certificates** (the fields `single`, `pair8`, `mixed`) and `ss7`, `nc7`. -/
theorem records43_of {F : F2Model} {H : HeckeF2 F} {rep : ℕ → F.Pt 43}
    (R : Records43Rest F H rep) (I : Sieve43Inputs F H rep) (C : Census43Src F rep)
    (E : F2Equiv F H) (DL : F2DiaLink F) : Records43 F H rep := by
  have hp : Nat.Prime 43 := by norm_num
  refine ⟨fun y hy hc _ h29 h91 h207 h221 => ?_, fun y₁ y₂ _ hc₁ hd₁ _ hc₂ hd₂ => ?_,
    fun y hy hc h8 h9 => ?_, R.ss7, R.nc7⟩
  · obtain ⟨i, hi1, hi2, b, hb, rfl⟩ := hc
    have hb' : ¬ 43 ∣ b := (Nat.Prime.coprime_iff_not_dvd hp).1 hb.symm
    rcases L43.mem_sources i hi1 hi2 with hs | hss | rfl | rfl | rfl | rfl
    · rw [← L43.sources_eq] at hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
      obtain ⟨a, ha, hid⟩ := I.ident e he
      have ha' : ¬ 43 ∣ a := (Nat.Prime.coprime_iff_not_dvd hp).1 ha.symm
      refine ⟨a, ha, not_principal_sieveDiv_dia E DL hp (by norm_num) 3 ha' hb' _ ?_⟩
      exact not_principal_of_ident I.link I.ring hid (L43.certs_check e he)
    · exact absurd (by rw [E.kind_dia hp (by norm_num) b hb' (rep i)] at hy; exact hy)
        (I.ss_src i hss)
    · exact absurd ⟨b, hb, rfl⟩ h29
    · exact absurd ⟨b, hb, rfl⟩ h91
    · exact absurd ⟨b, hb, rfl⟩ h207
    · exact absurd ⟨b, hb, rfl⟩ h221
  · obtain ⟨a, hk, hid⟩ := I.identp
    have HE := heckeEquiv_of E DL hp (by norm_num) hk
    have hcert : ∀ t ∈ L43p.sources,
        ¬ H.Principal (H.sieveDiv a 3 {rep t.1, (F.dia a)^[t.2.2] (rep t.2.1)}) := by
      intro t ht
      rw [← L43p.sources_eq] at ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      exact not_principal_of_ident I.link I.ring (hid e he) (L43p.certs_check e he)
    obtain ⟨i, hi1, hi2, b₁, hb₁, rfl⟩ := hc₁
    obtain ⟨j, hj1, hj2, b₂, hb₂, rfl⟩ := hc₂
    have hb₁' : ¬ 43 ∣ b₁ := (Nat.Prime.coprime_iff_not_dvd hp).1 hb₁.symm
    have hb₂' : ¬ 43 ∣ b₂ := (Nat.Prime.coprime_iff_not_dvd hp).1 hb₂.symm
    rw [E.deg_dia hp (by norm_num) b₁ hb₁', C.rep_deg i hi1 hi2] at hd₁
    rw [E.deg_dia hp (by norm_num) b₂ hb₂', C.rep_deg j hj1 hj2] at hd₂
    have hn : nSrc = 409 := rfl
    have hi := L43.deg8 i (by omega) hi1 hd₁
    have hj := L43.deg8 j (by omega) hj1 hd₂
    refine ⟨a, (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_of_isDiamondOrder hp hk) |>.symm, ?_⟩
    refine pair_all E DL hp (by norm_num) hk
      (fun c hc0 hcp => gen43 (a % 43) (Nat.mod_lt _ (by norm_num)) (isDiamondOrder_mod' hk) c hcp hc0)
      (fun Z => H.sieveDiv a 3 Z) (fun m Z => HE.sieveDiv_iter 3 m Z) (x := rep 2) (y := rep 3)
      (fun d hd hd2 => hcert (2, 2, d) ((L43p.mem d hd).1 hd2))
      (fun d hd => hcert (2, 3, d) (L43p.mem d hd).2.1)
      (fun d hd hd2 => hcert (3, 3, d) ((L43p.mem d hd).2.2 hd2))
      (rep i) (rep j) ?_ ?_ b₁ b₂ hb₁' hb₂'
    · rcases hi with rfl | rfl <;> simp
    · rcases hj with rfl | rfl <;> simp
  · obtain ⟨i, hi1, hi2, b, hb, rfl⟩ := hc
    have hb' : ¬ 43 ∣ b := (Nat.Prime.coprime_iff_not_dvd hp).1 hb.symm
    have hdeg : F.deg (F.dia b (rep i)) = srcDeg blocks i := by
      rw [E.deg_dia hp (by norm_num) b hb', C.rep_deg i hi1 hi2]
    have hs := L43m.mem_sources i hi1 hi2 (hdeg ▸ h8) (hdeg ▸ h9)
    rw [← L43m.sources_eq] at hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ha, hid⟩ := I.identm e he
    refine ⟨a, ha, not_principal_alphaDiv_dia E DL hp (by norm_num) _ 3
      (not_dvd_of_isDiamondOrder hp ha) hb' _ ?_⟩
    exact not_principal_of_ident I.link I.ring hid (L43m.certs_check e he)

end Paper57.Stage4.Sieve
