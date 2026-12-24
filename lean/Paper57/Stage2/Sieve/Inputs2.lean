import Paper57.Stage2.Sieve.Sieve53
import Paper57.Stage2.Sieve.OrdSieve
import Paper57.Stage2.Sieve.MixSieve
import Paper57.Stage2.Sieve.Sieve61
import Paper57.Stage2.Sieve.Sieve97
import Paper57.Stage2.Sieve.Sieve41
import Paper57.Stage2.Sieve.Sieve43
import Paper57.Stage2.Sieve.Sieve113
import Paper57.Stage2.Sieve.Sieve37

/-!
# Paper 57, Stage 2, track A: `LocalInputs2`, the narrower inputs of the local method

`LocalInputs2` replaces Stage 1's `LocalInputs`:
* the model is no longer uninterpreted: it consists of the closed points of `X₁(p)` over `ℚ`
  (`X : X1Model`, the shared interface), the closed points of `X₁(p)_{𝔽₂}` (`F : F2Model`), the
  specialisation of closed points (`R : RedModel X F`), the Hecke data on divisors of
  `X₁(p)_{𝔽₂}` (`H : HeckeF2 F`), the exceptional sets of Table 7 (`E : ExcSets F`) and the
  census map at `53` (`rep53`); the Stage 1 model is `toLocalModel X F R E`, whose `Z` is *defined*
  as the part off the `𝔽₂`-rational cusps of the reduction of the trace divisor;
* `hecke_sieve` is proved at `p = 53` (`hecke_sieve_53`) from `lem:hecke` (`hecke`, (O)), the (M)
  facts `hX`, `hR`, `equiv53`, the census `census53` (M/F) and the indexed sieve records
  `records53` (F); at the ordinary-only levels `47, 59, 67, 71, 79, 83, 101, 103, 107`
  (`ordHeckeSieve`) from `hecke`, the censuses `censusOrd` (M/F) and the type records
  `recordsOrd` (F); at `73, 89, 109` (`mixHeckeSieve`) from `hecke`, the censuses `censusMix`
  (M/F, with (O) `lem:frob2`) and the records `recordsMix` (F); at `61` (`hecke_sieve_61`) from
  `hecke`, `census61` (M/F) and `records61` (F); at `97` (`hecke_sieve_97`) from `hecke`,
  `census97` (M/F) and `records97` (F); at `41` (`hecke_sieve_41`) from `hecke`, `census41` (M/F)
  and `records41` (F); at `43` (`hecke_sieve_43`) from `hecke`, `census43` (M/F) and `records43`
  (F); at `37` (`hecke_sieve_37`) from `hecke`, `census37` (M/F) and `records37` (F); at `113`
  (`hecke_sieve_113`) from `hecke`, `census113` (M/F, O), `records113` (F) and the separate input
  `no_generic_o8_ss7` ((O) + (F), the one configuration for which the archive has no verified sieve
  record, see `Sieve113.lean`). So `hecke_sieve` is no longer an input: it is derived at all 160
  pairs, from the census and record hypotheses at 159 pairs and, at `(22, 113)`, also from
  `no_generic_o8_ss7`;
* the Stage 1 field `prop_37` (`37 ∉ S(9)`, `37 ∉ S(11)`) is replaced by the narrower `prop_37_Z`
  (the Section 6 content of `prop:37`, a statement on the defined `Z`), and `prop_37` is derived;
* the Section 5 field `prop_cusps` and the other Section 6 fields are those of Stage 1, verbatim,
  for the model `toLocalModel X F R E`, so they are statements about the real reduction.

`LocalInputs2.toLocalInputs` gives a Stage 1 `LocalInputs` (the split `37` / `41` / `43` / `53` /
`61` / `97` / `113` / ordinary-only / `73, 89, 109` of `hecke_sieve` is proved, `split_primes`),
and `local_exclusion2` the exclusion of all 160 pairs of Table 4.
-/

namespace Paper57.Stage2.Sieve

open Paper57

/-- Every prime of Table 4 is `37`, `41`, `43`, `53`, `61`, `97`, `113`, an ordinary-only level or a
mixed level. -/
lemma split_primes {p : ℕ} (hp : p ∈ allLocalPrimes) :
    p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 53 ∨ p = 61 ∨ p = 97 ∨ p = 113 ∨
      p ∈ OrdLevels.all.map (·.p) ∨ p ∈ MixLevels.all.map (·.p) := by
  rw [OrdLevels.all_primes, MixLevels.all_primes]
  simp only [allLocalPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  omega

/-- The number of pairs of Table 4: `160`, all of which have `hecke_sieve` derived. -/
lemma card_covered : ((List.range 23).map fun d => (localPrimes d).length).sum = 160 := by
  decide +kernel

/-- The narrower inputs of the local method (Sections 5 and 6). Categories as in Stage 1:
(E) external theorem, (O) original theory of the paper, (M) model comparison, (F) finite
computational evidence. -/
structure LocalInputs2 : Type 1 where
  /-- closed points of `X₁(p)` over `ℚ` and the closed point of a witness (shared interface) -/
  X : X1Model
  /-- closed points of `X₁(p)_{𝔽₂}` -/
  F : F2Model
  /-- specialisation of closed points modulo `2` -/
  R : RedModel X F
  /-- Hecke operators and principal divisors on `X₁(p)_{𝔽₂}` -/
  H : HeckeF2 F
  /-- the exceptional ordinary closed points of Table 7 -/
  E : ExcSets F
  /-- the closed point of `X₁(53)_{𝔽₂}` of each census source -/
  rep53 : ℕ → F.Pt 53
  /-- (M) the facts of the shared interface relating `pt` to witnesses -/
  hX : X1Link X
  /-- (M) specialisation preserves degree and commutes with the diamond operators -/
  hR : RedLink R
  /-- (O) `lem:hecke` (with (E) `lem:finite`, `lem:torsion`) for the real reduction -/
  hecke : HeckeLemma R H
  /-- (M) the diamond action at `53` (`⟨2⟩` generates `Δ(53)`) on closed points and divisors -/
  equiv53 : HeckeEquiv F H 53 2 26
  /-- (M/F) the census of `X₁(53)_{𝔽₂}` in degree `≤ 21`, including completeness -/
  census53 : Census53Link F rep53
  /-- (F) the non-principality records of the sieve at `53` (indexed, with provenance) -/
  records53 : Records53 F H rep53
  /-- the closed point of each census source at the ordinary-only levels -/
  repOrd : (L : OrdLevel) → ℕ → F.Pt L.p
  /-- (M/F) the censuses at the ordinary-only levels, including completeness -/
  censusOrd : ∀ L ∈ OrdLevels.all, OrdCensusLink F L (repOrd L)
  /-- (F) the type records of the sieve at the ordinary-only levels (ledger entries) -/
  recordsOrd : ∀ L ∈ OrdLevels.all, OrdRecords F H L (repOrd L)
  /-- the closed point of each census source at `73, 89, 109` -/
  repMix : (L : MixLevel) → ℕ → F.Pt L.p
  /-- (M/F, with (O) `lem:frob2`) the censuses at `73, 89, 109` -/
  censusMix : ∀ L ∈ MixLevels.all, MixCensusLink F H L (repMix L)
  /-- (F) the records of the sieve at `73, 89, 109` (ledger entries) -/
  recordsMix : ∀ L ∈ MixLevels.all, MixRecords F H L (repMix L)
  /-- the closed point of each census source at `61` -/
  rep61 : ℕ → F.Pt 61
  /-- (M/F) the census at `61` (and the diamond facts used there) -/
  census61 : Census61Link F H E rep61
  /-- (F) the records of the sieve at `61` -/
  records61 : Records61 F H rep61
  /-- the closed point of each census source at `97` -/
  rep97 : ℕ → F.Pt 97
  /-- (M/F) the census at `97` -/
  census97 : Census97Link F rep97
  /-- (F) the type records of the sieve at `97` -/
  records97 : Records97 F H rep97
  /-- the closed point of each census source at `41` -/
  rep41 : ℕ → F.Pt 41
  /-- (M/F) the census at `41` (and the diamond facts used there) -/
  census41 : Census41Link F H E rep41
  /-- (F) the records of the sieve at `41` -/
  records41 : Records41 F H rep41
  /-- the closed point of each census source at `43` -/
  rep43 : ℕ → F.Pt 43
  /-- (M/F) the census at `43` (and the diamond facts used there) -/
  census43 : Census43Link F H E rep43
  /-- (F) the records of the sieve at `43` -/
  records43 : Records43 F H rep43
  -- Section 5
  /-- (O; uses (E) `lem:finite`, `prop:gonality`, `lem:torsion`, `lem:closed`, `lem:stab`,
  `lem:fi` and (F) the formal-immersion computations of `formal_immersion.json`)
  `prop:cusps`: for a pair `(d, p)` of Table 4 with `p ≤ 71` and `p ≠ 53`, or with
  `p ∈ {97, 101}`, the reduction `Z` of the trace divisor of a point of order `p` over a number
  field of degree `d` is non-zero. -/
  prop_cusps : ∀ {d p : ℕ}, IsLocal d p → ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101) →
    ∀ w : PointOfOrder d p, (toLocalModel X F R E).Z w ≠ 0
  /-- the closed point of each census source at `113` -/
  rep113 : ℕ → F.Pt 113
  /-- (M/F, O) the census at `113` (and the diamond facts used there) -/
  census113 : Census113Link F H E rep113
  /-- (F) the records of the sieve at `113` -/
  records113 : Records113 F H rep113
  /-- (O) + (F) a per-configuration direct exclusion with **no counterpart statement in the paper**
  (manuscript finding M1: the proof of `prop:113` attributes this configuration to `prop:sieve`, but
  the archive has no sieve record for it). For a point of order `113` over a number field of degree
  `22`, `Z` is not a generic `O₈` (a point of the orbit of source `3`) plus one `SS₇`. Its proof is
  the `H₂`-invariance argument of the archive ledger (`degree22/support_coverage.json`, case 351):
  `lem:stab` (O) with the element of order `2` of `Δ(113)`, which fixes the generic `O₈` points
  ((F): their orbit has length `28`, census of degree 8 at 113) and `SS₇` (`lem:frob2`), so
  `2 ∣ c = 7`. -/
  no_generic_o8_ss7 : NoGenericO8SS7 R rep113
  -- Section 6
  /-- (O; uses `lem:stab`, `lem:orbits`, `lem:finite`, `lem:fi` b), `lem:torsion` d),
  `prop:gonality` b) (`gon_ℚ X₁(37) = 18`), (E) `37 ∉ S(1) ∪ S(3)`, [MSD] (the non-cuspidal
  rational points of `X₀(37)`), and (F) `audit11/stabilizers.m`, `audit11/decic37.m`,
  `audit11/decic37_jets.m`) the Section 6 content of `prop:37` (the part of its proof after "By
  `prop:cusps`, `prop:sieve`, `Z` is one of the orbits considered below"): for `d ∈ {9, 11}` and a
  point of order `37` over a number field of degree `d`, `Z` is none of the divisors listed for `37`
  in Table 7 for that `d` (`O₆`, `O₉`, `SS₉`; for `d = 11` also the two orbits of `O₁₀`). The
  Stage 1 field `prop_37` (`37 ∉ S(9)`, `37 ∉ S(11)`) is *derived* from it in `toLocalInputs`,
  with `prop_cusps` and `hecke_sieve_37`. -/
  prop_37_Z : ∀ {d : ℕ}, (d = 9 ∨ d = 11) → ∀ w : PointOfOrder d 37,
    ¬ (toLocalModel X F R E).table7 d 37 ((toLocalModel X F R E).Z w)
  /-- the closed point of each census source at `37` -/
  rep37 : ℕ → F.Pt 37
  /-- (M/F) the census at `37` -/
  census37 : Census37Link F E rep37
  /-- (F) + (M) the records of the sieve at `37` -/
  records37 : Records37 F H rep37
  /-- (O; uses (F) `known41_lifting.m`, (E) `lem:finite`, `prop:gonality`) `prop:41`: for
  `d ∈ {15, 16}` and a point of order `41` over a number field of degree `d`, `Z ≠ O₁₄`. -/
  prop_41 : ∀ {d : ℕ}, (d = 15 ∨ d = 16) → ∀ w : PointOfOrder d 41, ¬ IsOne (toLocalModel X F R E).O14_41 ((toLocalModel X F R E).Z w)
  /-- (O; uses (F) `stabilizers.m`, `lift43_14.m`, `known43_cot.m`) `prop:43`: for `d ∈ {13, 16}`
  and a point of order `43` over a number field of degree `d`, `Z` is not one of the divisors
  listed for `43` in Table 7 (`O₁₂, O₁₄, O₁₅, SS₁₄, 2SS₇, 2NC₇, SS₇ + NC₇`), all rows. -/
  prop_43 : ∀ {d : ℕ}, (d = 13 ∨ d = 16) → ∀ w : PointOfOrder d 43, ¬ (toLocalModel X F R E).entries43 ((toLocalModel X F R E).Z w)
  /-- (O; uses (F) `verify53_q3.py`, (E) Mazur) `prop:53`: for `9 ≤ d ≤ 21` and a point of order
  `53` over a number field of degree `d`, `Z ∉ {0, SS₁₃}`. -/
  prop_53 : ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
    (toLocalModel X F R E).Z w ≠ 0 ∧ ¬ IsOne ((toLocalModel X F R E).SS 53 13) ((toLocalModel X F R E).Z w)
  /-- (O; uses (F) `verify_reduction.m`, `relative61_ss20.m`, `relative61_o20.m`, (E) Mazur)
  `prop:61`: for `d ∈ {15, …, 19, 21, 22}` and a point of order `61` over a number field of
  degree `d`, `Z ∉ {SS₁₅, SS₂₀, O₂₀}`. -/
  prop_61 : ∀ {d : ℕ}, (15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) → ∀ w : PointOfOrder d 61,
    ¬ IsOne ((toLocalModel X F R E).SS 61 15) ((toLocalModel X F R E).Z w) ∧ ¬ IsOne ((toLocalModel X F R E).SS 61 20) ((toLocalModel X F R E).Z w) ∧ ¬ IsOne (toLocalModel X F R E).O20_61 ((toLocalModel X F R E).Z w)
  /-- (O; uses `lem:frob2`, `lem:stab`, `lem:orbits`, `lem:CM`, (E) `lem:finite`,
  `prop:gonality`) the first part of the proof of `prop:nonordinary`: for a pair `(d, p)` of
  Table 4 with `p ≥ 73`, `p ∉ {97, 101}`, if no ordinary point is in the support of `Z`, then
  `hD = D` for `h = ⟨2⟩`, `⟨h⟩` acts freely on the support of `D`, and so the order `k` of `⟨2⟩`
  in `Δ(p)` divides `d`. -/
  nonordinary_stab : ∀ {d p k : ℕ}, IsLocal d p → 73 ≤ p → p ≠ 97 → p ≠ 101 →
    IsDiamondOrder p 2 k → ∀ w : PointOfOrder d p, ¬ (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w) → k ∣ d
  /-- (O; `lem:Y73`, `lem:Y89`, with the first part of the proof of `prop:nonordinary`) the last
  step of the proof of `prop:nonordinary`: for `(d, p) ∈ {(9, 73), (18, 73), (22, 89)}`, the
  support of `Z` contains an ordinary point (otherwise `D` is the pullback of an effective
  divisor of degree `≤ 2` without cusps on `X₁(p)/⟨2⟩`, contradicting `lem:Y73`, `lem:Y89`). -/
  nonordinary_Y : ∀ {d p : ℕ}, (d = 9 ∧ p = 73 ∨ d = 18 ∧ p = 73 ∨ d = 22 ∧ p = 89) →
    ∀ w : PointOfOrder d p, (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w)
  /-- (O; uses `lem:stabgen`, `lem:CM`, (E) `lem:finite`, `prop:gonality`) `prop:97`: for
  `16 ≤ d ≤ 22` and a point of order `97` over a number field of degree `d`, `Z ≠ SS₁₆`. -/
  prop_97 : ∀ {d : ℕ}, 16 ≤ d → d ≤ 22 → ∀ w : PointOfOrder d 97, ¬ IsOne ((toLocalModel X F R E).SS 97 16) ((toLocalModel X F R E).Z w)
  /-- (O; uses `lem:stabgen`, `lem:orbits`, `lem:frob2`, (F) `stabilizers.m`, (E) `lem:finite`,
  `prop:gonality`) `prop:113`: for a point of order `113` over a number field of degree `22`,
  `Z ∉ {O₈, 2O₈, O₈ + SS₇, O₈ + NC₁₄}`. -/
  prop_113 : ∀ w : PointOfOrder 22 113, ¬ (toLocalModel X F R E).entries113 ((toLocalModel X F R E).Z w)

namespace LocalInputs2

/-- The Stage 1 inputs obtained from `LocalInputs2`: `hecke_sieve` is `hecke_sieve_37`,
`hecke_sieve_41`, `hecke_sieve_43`, `hecke_sieve_53`, `hecke_sieve_61`, `hecke_sieve_97`,
`hecke_sieve_113` at these primes, `ordHeckeSieve` at the ordinary-only levels and `mixHeckeSieve`
at `73, 89, 109`; `prop_37` is derived from `hecke_sieve_37`, `prop_cusps` and `prop_37_Z`; the
other fields are those of `LocalInputs2`. -/
def toLocalInputs (I : LocalInputs2) : LocalInputs where
  M := toLocalModel I.X I.F I.R I.E
  prop_cusps := I.prop_cusps
  hecke_sieve := by
    intro d p h w
    rcases split_primes (mem_allLocalPrimes h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hord | hmix
    · exact hecke_sieve_37 I.E I.hX I.hR I.hecke I.census37 I.records37 h w
    · exact hecke_sieve_41 I.E I.hX I.hR I.hecke I.census41 I.records41 h w
    · exact hecke_sieve_43 I.E I.hX I.hR I.hecke I.census43 I.records43 h w
    · exact hecke_sieve_53 I.E I.hX I.hR I.hecke I.equiv53 I.census53 I.records53 h w
    · exact hecke_sieve_61 I.E I.hX I.hR I.hecke I.census61 I.records61 h w
    · exact hecke_sieve_97 I.E I.hX I.hR I.hecke I.census97 I.records97 h w
    · exact hecke_sieve_113 I.E I.hX I.hR I.hecke I.census113 I.records113 I.no_generic_o8_ss7 h w
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hord
      left
      have hchk := List.all_eq_true.1 OrdLevels.all_check L hL
      have hdm := List.all_eq_true.1 OrdLevels.all_dmax L hL
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdm
      exact ordHeckeSieve I.E L hchk hdm.1 I.hX I.hR I.hecke (I.censusOrd L hL)
        (I.recordsOrd L hL) (hdm.2 d (mem_degs h)) w
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hmix
      right
      have hchk := List.all_eq_true.1 MixLevels.all_check L hL
      have hf := List.all_eq_true.1 MixLevels.all_facts L hL
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨hp7, hpl⟩, h61⟩, h97⟩, h101⟩, hcop⟩, hdm⟩, hT5⟩ := hf
      exact MixLevels.table7_of_sum hL h _ _
        (mixHeckeSieve I.E L hchk hT5 ⟨hpl, h61, h97, h101, hcop⟩ hp7 I.hX I.hR I.hecke
          (I.censusMix L hL) (I.recordsMix L hL) (hdm d (mem_degs h)) w)
  prop_37 := by
    have key : ∀ d, (d = 9 ∨ d = 11) → 37 ∉ S d := by
      rintro d hd ⟨-, ⟨w⟩⟩
      have hl : IsLocal d 37 := by rcases hd with rfl | rfl <;> decide
      rcases hecke_sieve_37 I.E I.hX I.hR I.hecke I.census37 I.records37 hl w with h0 | h7
      · exact I.prop_cusps hl (Or.inl ⟨by norm_num, by norm_num⟩) w h0
      · exact I.prop_37_Z hd w h7
    exact ⟨key 9 (Or.inl rfl), key 11 (Or.inr rfl)⟩
  prop_41 := I.prop_41
  prop_43 := I.prop_43
  prop_53 := I.prop_53
  prop_61 := I.prop_61
  nonordinary_stab := I.nonordinary_stab
  nonordinary_Y := I.nonordinary_Y
  prop_97 := I.prop_97
  prop_113 := I.prop_113

/-- The model of `toLocalInputs` is the real one. -/
lemma toLocalInputs_M (I : LocalInputs2) : I.toLocalInputs.M = toLocalModel I.X I.F I.R I.E := rfl

end LocalInputs2

/-- **The local exclusion from the narrower inputs**: no pair `(d, p)` of Table 4 occurs. -/
theorem local_exclusion2 (I : LocalInputs2) {d p : ℕ} (h : IsLocal d p) : p ∉ S d :=
  local_exclusion I.toLocalInputs h

end Paper57.Stage2.Sieve
