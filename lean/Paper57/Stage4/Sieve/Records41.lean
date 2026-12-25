import Paper57.Stage4.Sieve.Pairs
import Paper57.Stage4.Sieve.L41p.Data
import Paper57.Stage4.Sieve.L41.Data
import Paper57.Stage4.Sieve.L41m.Data
import Paper57.Stage3.Unify.Exc
import Paper57.Stage2.Sieve.Sieve41

/-!
# Paper 57, Stage 4, track S: the sieve records at `41` from `lem:mult` certificates

Paper: `sections/05_local.tex` (`prop:sieve`, Table 7 rows at `41`), `lem:mult`
(`sections/02_notation.tex:125-133`). Replaces the (F) fields `single`, `pair8` and `mixed` of
Stage 2's `Records41` (`Stage2/Sieve/Sieve41.lean`; `degree16/independent_rank_checks.json` entries 0, 1,
2: 433, 42 and 23 matrices, not archived) by 433 + 42 + 23 kernel-checked certificates (`L41.certs`,
`L41p.certs`, `L41m.certs`). Only the native-Magma fields `ss` and `nc` remain (F).

The certificates come from a **fresh run** of the archive's audit scripts (`audit11/full41/build.m`,
`stage2.m`, `full_sieve.py`, unchanged except for paths) on the archive's census
`degree16/sources41.m` (435 sources, the numbering of `Level41`): `scripts/stage4/S/regen.sh 41 10
degree16/sources41.m d16`. The sieve uses `α = 1` (`J₁(41)(ℚ)` finite): `A₃ x` for every
ordinary source `x ≠ 79` (source `1` is `SS₅`, source `79` the exceptional `O₁₄`), with `𝓛 = 𝓜 = 2K`
(`n = 150 = 3g - 3`, `g = 51`; products in `N = 350 = 7g - 7` coordinates). The mixed sieve
(`degree16/mixed_sieve.py`: `α = σ² - 1`, sources of degree `8..11`) is the same run with
`STAGE4_ALPHA='{"2":1,"0":-1}' STAGE4_DEGREES='[8,9,10,11]' STAGE4_SUFFIX=_mixed` (23 certificates,
no exception, as in the archive). The pair sieve (`degree16/pair_sieve.py`: `A₃(x_i + σ^d x_j)` for the
degree-8 sources `i ≤ j` in `{2, 3}`, `d < 20`, `d ≤ 10` if `i = j`) is the same run with
`STAGE4_PAIRS=16 STAGE4_SUFFIX=_pair` (42 certificates, no exception, as in the archive); all pairs
`{⟨b₁⟩x_i, ⟨b₂⟩x_j}` are reduced to these tasks by `Pairs.pair_all` (the generator check `gen41`).

* `Records41Rest`: the other two fields of `Records41` (`ss`, `nc`), verbatim with their categories.
* `Sieve41Inputs`: `PrincipalLink`, `SectionRing` (table `L41.T`), `MultIdent` for `A₃ x_i` and for
  `(⟨a⟩² - 1) A₃ x_i` (`⟨a⟩` a generator of `Δ(41)`: the archive's `σ = ⟨r⟩⁻¹`) for each certified
  source, and the (F) fact that source `1` is not ordinary.
* `records41_of`: `Records41` from these, the census `Census41Src` (for the degrees of the sources),
  `F2Equiv` and `F2DiaLink` (for the orbit translates); all three are inputs of the Stage 3 endpoint.

**Formally weaker?** As at 37 (`Records37.lean`): the new inputs contain no non-principality
statement; the field `single` (433 (F) exclusions) is narrowed to the multiplication table, the
identification of each divisor and its jets ((M), with (F) data that Lean does not check; review S), and kernel
computation.
-/

namespace Paper57.Stage4.Sieve

open TauCeti Paper57.Stage2.Sieve Paper57.Stage2.Sieve.Level41

/-- The fields `ss` and `nc` of `Records41`, verbatim (with their categories). -/
structure Records41Rest (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 41) : Prop where
  /-- (F, with the `Δ(41)`-symmetry of the two points) `SS₅`, `2SS₅`, `3SS₅`: `A₃ Z` is not principal
  (`audit11/supersingular41.log`, `audit11/P41_NC5_clean.log`, `degree15/exceptional41.log`) -/
  ss : ∀ Z : Multiset (F.Pt 41), (∀ y ∈ Z, F.kind y = FKind.supersingular ∧ F.deg y = 5) →
    Z ≠ 0 → Multiset.card Z ≤ 3 → ¬ H.Principal (H.aDiv 3 Z)
  /-- (F, with the symmetry) `NC₁₀`, `NC₁₀ + SS₅`: `A₃ Z` is not principal (`audit11/P41_cusps.log`,
  `degree15/exceptional41.log`) -/
  nc : ∀ Z : Multiset (F.Pt 41),
    (∀ y ∈ Z, (F.kind y = FKind.supersingular ∧ F.deg y = 5) ∨
      (F.kind y = FKind.nonRatCusp ∧ F.deg y = 10)) →
    (∃ y ∈ Z, F.kind y = FKind.nonRatCusp) → F.divDeg Z ≤ 16 → ¬ H.Principal (H.aDiv 3 Z)

/-- (M), (F) The inputs of the sieve certificates at `41`. -/
structure Sieve41Inputs (F : F2Model) (H : HeckeF2 F) (rep : ℕ → F.Pt 41) : Type 1 where
  /-- the function field of `X₁(41)_{𝔽₂}` -/
  K : Type
  [instField : Field K]
  [instAlg : Algebra (ZMod 2) K]
  /-- (E)+(M) `K` is an algebraic function field over `𝔽₂` -/
  hK : IsFunctionField (ZMod 2) K
  /-- the places of `K` corresponding to the closed points of the Stage 2 model -/
  pt : F.Pt 41 → Place (ZMod 2) K
  /-- (M) the meaning of `Principal` at `41` -/
  link : PrincipalLink F H 41 K hK pt
  /-- the divisor of the line bundle `2K` -/
  A : Divisor (ZMod 2) K
  /-- the basis of `H⁰(X₁(41)_{𝔽₂}, 2K)` of the audit scripts (`s i`, `i < 150`) -/
  s : ℕ → K
  /-- the product basis (`p k`, `k < 350`) -/
  p : ℕ → K
  /-- (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L41.T`, `audit11/full_sieve.py`
  function `tensor` on the regenerated `units_data.m`; Sturm bound `560 < 1300`) -/
  ring : SectionRing A L41.n L41.N L41.T s p
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `A₃ x_i` for its source `i`
  (`d16/full41/sieve.json` of the fresh run, entries `positive_support`, `negative_support`) -/
  ident : ∀ e ∈ L41.certs, MultIdent pt A L41.n s (H.aDiv 3 {rep e.1}) e.2
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each mixed-sieve certificate is the `lem:mult` certificate of `(⟨a⟩² - 1) A₃ x_i` for its
  source `i`, for some generator `⟨a⟩` of `Δ(41)` (`d16/full41/sieve_mixed.json`) -/
  identm : ∀ e ∈ L41m.certs, ∃ a, Paper57.IsDiamondOrder 41 a 20 ∧
    MultIdent pt A L41.n s (H.alphaDiv a [(1, 2), (-1, 0)] 3 {rep e.1}) e.2
  /-- (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), for one generator `σ = ⟨a⟩` of `Δ(41)` (the archive's `σ = ⟨r⟩⁻¹`), each pair certificate
  `((i, j, d), C)` is the `lem:mult` certificate of `A₃ (x_i + σ^d x_j)` (`d16/full41/sieve_pair.json`) -/
  identp : ∃ a, Paper57.IsDiamondOrder 41 a 20 ∧ ∀ e ∈ L41p.certs,
    MultIdent pt A L41.n s (H.aDiv 3 {rep e.1.1, (F.dia a)^[e.1.2.2] (rep e.1.2.1)}) e.2
  /-- (F) source `1` is the supersingular point `SS₅` (`degree16/sources41.m`, first record: ordinary
  flag `false`; `Level41.ssSrc`) -/
  rep1_ss : F.kind (rep 1) ≠ FKind.ordinary

attribute [instance] Sieve41Inputs.instField Sieve41Inputs.instAlg

open Paper57.Stage3.Unify in
/-- `A_q ⟨b⟩x = ⟨b⟩ A_q x`. -/
lemma aDiv_dia {F : F2Model} {H : HeckeF2 F} {p : ℕ} (E : F2Equiv F H) (hp : p.Prime) (h5 : 5 ≤ p)
    {b : ℕ} (q : ℕ) (hb : ¬ p ∣ b) (x : F.Pt p) :
    H.aDiv q {F.dia b x} = F.tr (F.dia b) (H.aDiv q {x}) := by
  have h1 : F.divOf ({F.dia b x} : Multiset (F.Pt p)) = F.tr (F.dia b) (F.divOf {x}) := by
    rw [← F2Model.divOf_map]; simp
  unfold HeckeF2.aDiv
  rw [h1, E.A_dia hp h5 b hb]

lemma L41.mem_sources (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 435) :
    i ∈ L41.sources ∨ i = 1 ∨ i = 79 := by
  have hs : L41.sources = (List.range' 2 434).filter (fun j => j ≠ 79) := by decide +kernel
  by_cases hi1 : i = 1
  · exact Or.inr (Or.inl hi1)
  by_cases hi79 : i = 79
  · exact Or.inr (Or.inr hi79)
  left
  rw [hs, List.mem_filter, List.mem_range'_1]
  exact ⟨⟨by omega, by omega⟩, by simpa using hi79⟩

lemma L41m.mem_sources (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 435) (h8 : 8 ≤ srcDeg blocks i)
    (h11 : srcDeg blocks i ≤ 11) : i ∈ L41m.sources := by
  have hs : L41m.sources = List.range' 2 23 := by decide +kernel
  have hc : (List.range' 1 435).all (fun j => !(decide (8 ≤ srcDeg blocks j) && decide (srcDeg blocks j ≤ 11))
      || (decide (2 ≤ j) && decide (j ≤ 24))) = true := by decide +kernel
  rw [List.all_eq_true] at hc
  have := hc i (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at this
  rw [hs, List.mem_range'_1]
  omega

/-- Every residue `0 < c < 41` is `± a₀^n`, `n < 20`, for every generator `a₀` of `Δ(41)`. -/
lemma gen41 : ∀ a0 < 41, Paper57.IsDiamondOrder 41 a0 20 → ∀ c < 41, 0 < c →
    ∃ n < 20, c = a0 ^ n % 41 ∨ c = (41 - 1) * a0 ^ n % 41 := by decide +kernel

lemma L41.deg8 : ∀ i < 436, 1 ≤ i → srcDeg blocks i = 8 → i = 2 ∨ i = 3 := by decide +kernel

lemma L41p.mem : ∀ d < 20, (d ≤ 10 → (2, 2, d) ∈ L41p.sources) ∧ (2, 3, d) ∈ L41p.sources ∧
    (d ≤ 10 → (3, 3, d) ∈ L41p.sources) := by
  have h : (List.range 20).all (fun d => (!decide (d ≤ 10) || L41p.sources.contains (2, 2, d)) &&
      L41p.sources.contains (2, 3, d) && (!decide (d ≤ 10) || L41p.sources.contains (3, 3, d))) = true := by
    decide +kernel
  intro d hd
  have := List.all_eq_true.1 h d (List.mem_range.2 hd)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.contains_iff_mem] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨fun hd2 => h1.resolve_left (by omega), h2, fun hd2 => h3.resolve_left (by omega)⟩

open Paper57.Stage3.Unify Paper57.Stage2.Stab in
/-- **`Records41` from the certificates** (the fields `single`, `pair8`, `mixed`) and `ss`, `nc`. -/
theorem records41_of {F : F2Model} {H : HeckeF2 F} {rep : ℕ → F.Pt 41}
    (R : Records41Rest F H rep) (I : Sieve41Inputs F H rep) (C : Census41Src F rep)
    (E : F2Equiv F H) (DL : F2DiaLink F) : Records41 F H rep := by
  have hp : Nat.Prime 41 := by norm_num
  refine ⟨fun y hy hc _ hexc => ?_, fun y₁ y₂ _ hc₁ hd₁ _ hc₂ hd₂ => ?_,
    fun y hy hc h8 h11 => ?_, R.ss, R.nc⟩
  · obtain ⟨i, hi1, hi2, b, hb, rfl⟩ := hc
    have hb' : ¬ 41 ∣ b := (Nat.Prime.coprime_iff_not_dvd hp).1 hb.symm
    rcases L41.mem_sources i hi1 hi2 with hs | rfl | rfl
    · rw [← L41.sources_eq] at hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
      rw [aDiv_dia E hp (by norm_num) 3 hb', E.principal_dia hp (by norm_num) b hb']
      exact not_principal_of_ident I.link I.ring (I.ident e he) (L41.certs_check e he)
    · exact absurd (by rw [E.kind_dia hp (by norm_num) b hb' (rep 1)] at hy; exact hy) I.rep1_ss
    · exact absurd ⟨b, hb, rfl⟩ hexc
  · obtain ⟨a, hk, hid⟩ := I.identp
    have HE := heckeEquiv_of E DL hp (by norm_num) hk
    have hcert : ∀ t ∈ L41p.sources,
        ¬ H.Principal (H.aDiv 3 {rep t.1, (F.dia a)^[t.2.2] (rep t.2.1)}) := by
      intro t ht
      rw [← L41p.sources_eq] at ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      exact not_principal_of_ident I.link I.ring (hid e he) (L41p.certs_check e he)
    have hD : ∀ m (Z : Multiset (F.Pt 41)), H.aDiv 3 (Z.map ((F.dia a)^[m])) =
        F.tr ((F.dia a)^[m]) (H.aDiv 3 Z) := by
      intro m Z; unfold HeckeF2.aDiv; rw [F2Model.divOf_map, HE.A_iter]
    obtain ⟨i, hi1, hi2, b₁, hb₁, rfl⟩ := hc₁
    obtain ⟨j, hj1, hj2, b₂, hb₂, rfl⟩ := hc₂
    have hb₁' : ¬ 41 ∣ b₁ := (Nat.Prime.coprime_iff_not_dvd hp).1 hb₁.symm
    have hb₂' : ¬ 41 ∣ b₂ := (Nat.Prime.coprime_iff_not_dvd hp).1 hb₂.symm
    rw [E.deg_dia hp (by norm_num) b₁ hb₁', C.rep_deg i hi1 hi2] at hd₁
    rw [E.deg_dia hp (by norm_num) b₂ hb₂', C.rep_deg j hj1 hj2] at hd₂
    have hn : nSrc = 435 := rfl
    have hi := L41.deg8 i (by omega) hi1 hd₁
    have hj := L41.deg8 j (by omega) hj1 hd₂
    refine pair_all E DL hp (by norm_num) hk
      (fun c hc0 hcp => gen41 (a % 41) (Nat.mod_lt _ (by norm_num)) (isDiamondOrder_mod' hk) c hcp hc0)
      (fun Z => H.aDiv 3 Z) hD (x := rep 2) (y := rep 3)
      (fun d hd hd2 => hcert (2, 2, d) ((L41p.mem d hd).1 hd2))
      (fun d hd => hcert (2, 3, d) (L41p.mem d hd).2.1)
      (fun d hd hd2 => hcert (3, 3, d) ((L41p.mem d hd).2.2 hd2))
      (rep i) (rep j) ?_ ?_ b₁ b₂ hb₁' hb₂'
    · rcases hi with rfl | rfl <;> simp
    · rcases hj with rfl | rfl <;> simp
  · obtain ⟨i, hi1, hi2, b, hb, rfl⟩ := hc
    have hb' : ¬ 41 ∣ b := (Nat.Prime.coprime_iff_not_dvd hp).1 hb.symm
    have hdeg : F.deg (F.dia b (rep i)) = srcDeg blocks i := by
      rw [E.deg_dia hp (by norm_num) b hb', C.rep_deg i hi1 hi2]
    have hs := L41m.mem_sources i hi1 hi2 (hdeg ▸ h8) (hdeg ▸ h11)
    rw [← L41m.sources_eq] at hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ha, hid⟩ := I.identm e he
    refine ⟨a, ha, not_principal_alphaDiv_dia E DL hp (by norm_num) _ 3
      (not_dvd_of_isDiamondOrder hp ha) hb' _ ?_⟩
    exact not_principal_of_ident I.link I.ring hid (L41m.certs_check e he)

end Paper57.Stage4.Sieve
