import Paper57.Stage2.Stab.Core

/-!
# Paper 57, Stage 2, track A2: the applications of `lem:stab`, and `LocalInputs3`

One module (merged from the former `Apps.lean`, `Cusps.lean`, `P37.lean`, `P43_61.lean`,
`P41.lean` and `Local3.lean`, importing only `Core`: Lake's traces grow by a factor of about `3`
per import level and add up over the imports, and the deeper graph overflowed the stack of
`lake build`).

Sections: `prop:nonordinary` (first part), `prop:97`, `prop:113`; `prop:cusps` and
`no_generic_o8_ss7`; `prop:37`; `prop:43` and `prop:61`; `prop:41`; `LocalInputs3`.

## `LocalInputs3`

`LocalInputs3` is track A's `Sieve.LocalInputs2` with the fields proved by the `lem:stab`
arguments removed or restricted, and with `StabInputs X F R` and `StabFix F E rep113` added.
`LocalInputs3.toLocalInputs2 : LocalInputs3 → Sieve.LocalInputs2` proves the removed fields and the
restricted fields (the split of the cases is proved):

| `LocalInputs2` field | in `LocalInputs3` | proof |
|---|---|---|
| `nonordinary_stab` | removed | `nonordinary_stab_of` |
| `prop_97` | removed | `prop_97_of` |
| `prop_113` | removed | `prop_113_of` |
| `no_generic_o8_ss7` | removed | `no_generic_o8_ss7_of` |
| `prop_cusps` | restricted to `prop_cusps_fi` (`PropCuspsFI`: `p ∈ {37, 43, 61, 67}`, `(16, 97)`, `(20, 97)`) | `prop_cusps_of` |
| `prop_37_Z` | restricted to `prop_37_rest` (`Prop37Rest`: `d = 9`: the closed point is not `⟨4⟩`-fixed (char. 0); `d = 11`: second `O₁₀`) | `prop_37_Z_of` |
| `prop_43` | restricted to `prop_43_rest` (`Prop43Rest`: `d = 16`, `O₁₄`) | `prop_43_of` |
| `prop_61` | removed | `prop_61_of` |
| `prop_41` | replaced by `lift41` (`Lift41`, (F) + (M): the explicit points behind `O₁₄`) | `prop_41_of` |

All the other fields of `LocalInputs2` are kept verbatim.
-/

namespace Paper57.Stage2.Stab

/-! ## `prop:nonordinary` (first part), `prop:97`, `prop:113`

* `nonordinary_stab_of`: the `LocalInputs2` field `nonordinary_stab` (first part of the proof of
  `prop:nonordinary`), from `lem:frob2`, `lem:finite`, `prop:gonality` a), `lem:stab` and
  `lem:orbits`.
* `prop_97_of`: the field `prop_97` (`prop:97`), with `α = (⟨2⟩ - 1)(1 + ⟨8⟩)`
  (`⟨2⟩` generates the subgroup of order `24` of `Δ(97)`, as `σ²` does; `8 = 5^6 = σ⁶`, `σ = 5`).
* `prop_113_of`: the field `prop_113` (`prop:113`), with `α = (⟨40⟩ - 1)(⟨2⟩ - 1)`.
-/

section AppsSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-! ## Arithmetic -/

/-- The primes of `prop:nonordinary`. -/
theorem nonord_primes : ∀ p ∈ allLocalPrimes, 73 ≤ p → p ≠ 97 → p ≠ 101 →
    p ∈ ([73, 79, 83, 89, 103, 107, 109, 113] : List ℕ) := by
  decide

set_option maxRecDepth 10000 in
/-- They are primes below `10^5`, not strange (`[DSt, Table 2]` as transcribed). -/
theorem nonord_facts : ∀ p ∈ ([73, 79, 83, 89, 103, 107, 109, 113] : List ℕ),
    p.Prime ∧ p < 10 ^ 5 ∧ (strangeRaw.lookup p).getD [] = [] := by
  decide

/-! ## `prop:nonordinary`, first part -/

/-- **The field `nonordinary_stab` of `LocalInputs2`** (the first part of the proof of
`prop:nonordinary`): for `(d, p)` in Table 4 with `p ≥ 73`, `p ∉ {97, 101}`, if no ordinary point
is in the support of `Z`, then the order `k` of `⟨2⟩` in `Δ(p)` divides `d`.

Proof (the paper's): `hZ = Z` for `h = ⟨2⟩` by `lem:frob2`; `p` is not strange, so
`(h - 1) J₁(p)(ℚ)` is finite (`lem:finite`); `d + c ≤ 2d ≤ 44 < gon` (`prop:gonality` a)), so
`hD = D` (`lem:stab`), and as `[ℚ(x):ℚ] ≤ 22 < (p-1)/3`, `ord(h)` divides `[ℚ(x):ℚ]`, which
divides `d` (`lem:orbits`). -/
theorem nonordinary_stab_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X)
    (hR : RedLink R) :
    ∀ {d p k : ℕ}, IsLocal d p → 73 ≤ p → p ≠ 97 → p ≠ 101 →
      IsDiamondOrder p 2 k → ∀ w : PointOfOrder d p,
        ¬ (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w) → k ∣ d := by
  intro d p k hl h73 h97 h101 hk w hno
  have hb := isLocal_bounds hl
  obtain ⟨hp, hlt, hnone⟩ := nonord_facts p (nonord_primes p (mem_allLocalPrimes hl) h73 h97 h101)
  have h5 : 5 ≤ p := by omega
  have h2 : ¬ p ∣ 2 := not_dvd_of_lt (by norm_num) (by omega)
  have hZ : (R.Zfull w).map (F.dia 2) = R.Zfull w := by
    apply map_eq_of_fix
    intro y hy
    apply S.frob2 hp h5
    have hnr := RedModel.Zfull_not_ratCusp w y hy
    have hmem : y ∈ (R.Zsub w).map Subtype.val := by rw [R.Zsub_val]; exact hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hmem
    have hno' : toKind (F.kind x.val) ≠ Kind.ordinary := fun h => hno ⟨x, hx, h⟩
    rcases h' : F.kind x.val with _ | _ | _ | _
    · exact absurd (by rw [h']; rfl) hno'
    · exact Or.inl rfl
    · exact absurd h' hnr
    · exact Or.inr rfl
  have hgon : d + F.divDeg (R.Cprime w) < S.gon p := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound p hp h5
    have h3 : 73 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h73 2
    omega
  have hfin := S.diamondFinite_not_strange hp h5 hlt hnone h2
  have hdeg : X.deg (X.pt w) ≤ d := Nat.le_of_dvd (by omega) (hX.pt_deg_dvd w)
  have key := stab_dvd_deg S.pic S.picDia S.geom hX (RedLink.toAt hR p) (S.ratCusp p hp h5)
    (S.redPic p hp h5) S.closed hp h5 h2 hfin w hZ hgon (by omega)
  rw [isDiamondOrder_eq hp h2 hk]
  exact key.trans (hX.pt_deg_dvd w)

/-! ## `prop:113` -/

theorem ord_113 : ordDelta 113 40 = 8 ∧ ordDelta 113 2 = 14 := by decide

/-- **The field `prop_113` of `LocalInputs2`** (`prop:113`): for a point of order `113` over a
number field of degree `22`, `Z ∉ {O₈, 2O₈, O₈ + SS₇, O₈ + NC₁₄}`.

Proof (the paper's): `Z = Z₈ + Z₂` with `h₈ Z₈ = Z₈` (`h₈ = ⟨40⟩`, (F) `StabFix.o8`) and
`h₂ Z₂ = Z₂` (`h₂ = ⟨2⟩`, `lem:frob2`). For `α = (h₈ - 1)(h₂ - 1) = h₈h₂ + 1 - h₈ - h₂`,
`α J₁(113)(ℚ)` is finite (`113` is not strange), `α Z = 0`, and `2(d + c) ≤ 88 < gon`, so
`h₈h₂D + D = h₈D + h₂D` (`lem:stabgen`, `k = 2`). The closed point `x` of `D` occurs on the left,
so `h₈ x = x` or `h₂ x = x`, and `8` or `14` divides `[ℚ(x):ℚ]`, a divisor of `22`
(`lem:orbits`). -/
theorem prop_113_of (S : StabInputs X F R) (E : ExcSets F) {rep113 : ℕ → F.Pt 113}
    (SF : StabFix F E rep113) (hX : X1Link X) (hR : RedLink R) :
    ∀ w : PointOfOrder 22 113, ¬ (toLocalModel X F R E).entries113 ((toLocalModel X F R E).Z w) := by
  intro w hent
  have hp : (113 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 113 := by norm_num
  have hF := S.fdia
  -- `Z = Z₈ + Z₂`
  obtain ⟨Z8, Z2, hdec, h8, h2⟩ : ∃ Z8 Z2 : Multiset (F.Pt 113), R.Zfull w = Z8 + Z2 ∧
      Z8.map (F.dia 40) = Z8 ∧ Z2.map (F.dia 2) = Z2 := by
    have hss : ∀ z : NR F 113, toKind (F.kind z.val) = Kind.supersingular ∨
        toKind (F.kind z.val) = Kind.nonRationalCusp → F.dia 2 z.val = z.val := by
      intro z hz
      apply S.frob2 hp h5
      rcases hz with hz | hz
      · exact Or.inl (kind_of_toKind_ss hz)
      · exact Or.inr (kind_of_toKind_nc hz z.property)
    rcases hent with h | h | h | h
    · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
      exact ⟨{y.val}, 0, by rw [hZ, add_zero], by simp [SF.o8 _ hy], by simp⟩
    · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
      exact ⟨{y.val, z.val}, 0, by rw [hZ, add_zero], by simp [SF.o8 _ hy, SF.o8 _ hz], by simp⟩
    · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
      refine ⟨{y.val}, {z.val}, by rw [hZ]; rfl, by simp [SF.o8 _ hy], ?_⟩
      simp [hss z (Or.inl hz.1)]
    · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
      refine ⟨{y.val}, {z.val}, by rw [hZ]; rfl, by simp [SF.o8 _ hy], ?_⟩
      simp [hss z (Or.inr hz.1)]
  have hd40 : ¬ 113 ∣ 40 := by norm_num
  have hd2 : ¬ 113 ∣ 2 := by norm_num
  have hd80 : ¬ 113 ∣ 80 := by norm_num
  have hd1 : ¬ 113 ∣ 1 := by norm_num
  have hgs : ∀ g ∈ [80, 1], ¬ 113 ∣ g := by simp [hd80, hd1]
  have hgs' : ∀ g ∈ [40, 2], ¬ 113 ∣ g := by simp [hd40, hd2]
  have hnone : (strangeRaw.lookup 113).getD [] = [] := by decide
  have hfin := alphaH_finite S.lem_finite_gen hp h5 (gs := [80, 1]) (gs' := [40, 2]) rfl hgs hgs'
    (fun χ hχ => absurd hχ (S.not_strange hp (by norm_num) hnone χ))
  have hmap80 : ∀ M : Multiset (F.Pt 113), M.map (F.dia 80) = (M.map (F.dia 40)).map (F.dia 2) ∧
      M.map (F.dia 80) = (M.map (F.dia 2)).map (F.dia 40) := by
    intro M
    rw [Multiset.map_map, Multiset.map_map]
    constructor
    · exact Multiset.map_congr rfl (fun y _ => by
        rw [show (80 : ℕ) = 2 * 40 by norm_num, hF.dia_mul hp h5 2 40 y hd2 hd40]; rfl)
    · exact Multiset.map_congr rfl (fun y _ => by
        rw [show (80 : ℕ) = 40 * 2 by norm_num, hF.dia_mul hp h5 40 2 y hd40 hd2]; rfl)
  have hmap1 : ∀ M : Multiset (F.Pt 113), M.map (F.dia 1) = M := fun M =>
    map_eq_of_fix (fun y _ => hF.dia_one hp h5 y)
  have hZ : ([80, 1].map fun g => (R.Zfull w).map (F.dia g)).sum =
      ([40, 2].map fun g => (R.Zfull w).map (F.dia g)).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hdec,
      Multiset.map_add, hmap1]
    rw [(hmap80 Z8).1, (hmap80 Z2).2, h8, h2]
    abel
  have hgon : [80, 1].length * (22 + F.divDeg (R.Cprime w)) < S.gon 113 := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound 113 hp h5
    simp only [List.length_cons, List.length_nil]
    omega
  have key := stabgen_trace S hX hR hp h5 (gs := [80, 1]) (gs' := [40, 2]) rfl hgs hgs' hfin w hZ
    hgon
  simp only [actD_cons, actD_nil, add_zero, map_dia_one S.geom hp h5] at key
  -- the closed point `x` of `D` occurs on the left
  have hx : X.pt w ∈ (X.trace w).map (X.dia 40) + (X.trace w).map (X.dia 2) := by
    rw [← key]; exact Multiset.mem_add.mpr (Or.inr (pt_mem_trace hX w))
  have hn : X.deg (X.pt w) ∣ 22 := hX.pt_deg_dvd w
  have hn1 := hX.deg_pos (X.pt w)
  have hn22 : X.deg (X.pt w) ≤ 22 := Nat.le_of_dvd (by norm_num) hn
  rcases Multiset.mem_add.mp hx with h | h
  · have hfix := (eq_of_mem_map_trace w h).symm
    have := orbits S.geom hp h5 hd40 ⟨X.pt w, hX.pt_not_cusp w, rfl, hfix⟩ (by omega)
    rw [ord_113.1] at this
    interval_cases (X.deg (X.pt w)) <;> omega
  · have hfix := (eq_of_mem_map_trace w h).symm
    have := orbits S.geom hp h5 hd2 ⟨X.pt w, hX.pt_not_cusp w, rfl, hfix⟩ (by omega)
    rw [ord_113.2] at this
    interval_cases (X.deg (X.pt w)) <;> omega

/-! ## `prop:97` -/

theorem ord_97 : ordDelta 97 2 = 24 ∧ ordDelta 97 4 = 12 ∧ ordDelta 97 8 = 8 ∧
    ordDelta 97 16 = 6 := by decide

/-- **The field `prop_97` of `LocalInputs2`** (`prop:97`): for `16 ≤ d ≤ 22` and a point of order
`97` over a number field of degree `d`, `Z ≠ SS₁₆`.

Proof (the paper's, with `σ² ↦ ⟨2⟩`, which generates the subgroup of order `24` of `Δ(97)`, and
`u = σ⁶ ↦ ⟨8⟩`, `8 = 5^6`): `⟨2⟩` fixes `SS₁₆` (`lem:frob2`); for
`α = (⟨2⟩ - 1)(1 + ⟨8⟩) = ⟨2⟩ + ⟨16⟩ - 1 - ⟨8⟩` and a strange `χ` (of order `12`), `χ(8) = -1`, so
`α J₁(97)(ℚ)` is finite (`lem:finite`); `α Z = 0`, `c = d - 16` and `2(d + c) ≤ 56 < gon`, so
`⟨2⟩(D + ⟨8⟩D) = D + ⟨8⟩D` (`lem:stabgen`, `k = 2`). For the closed point `x` of `D`
(`[ℚ(x):ℚ] = n ∣ d`, `n ≤ 22 < 96/3`), `x ∈ {⟨2⟩x, ⟨16⟩x}` and `⟨8⟩x ∈ {⟨2⟩x, ⟨16⟩x}`; by
`lem:orbits` (`ord⟨2⟩ = 24`, `ord⟨4⟩ = 12`, `ord⟨8⟩ = 8`, `ord⟨16⟩ = 6`) each case contradicts
`n ∣ d`, `16 ≤ d ≤ 22` (this replaces the paper's last sentence, "`24` divides `2d`", by the same
freeness argument for `⟨2⟩` on `{x, ⟨8⟩x}`). -/
theorem prop_97_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) :
    ∀ {d : ℕ}, 16 ≤ d → d ≤ 22 → ∀ w : PointOfOrder d 97,
      ¬ IsOne ((toLocalModel X F R E).SS 97 16) ((toLocalModel X F R E).Z w) := by
  intro d h16 h22 w hone
  have hp : (97 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 97 := by norm_num
  have hF := S.fdia
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w hone
  have hy2 : F.dia 2 y.val = y.val := S.frob2 hp h5 _ (Or.inl (kind_of_toKind_ss hy.1))
  have hd2 : ¬ 97 ∣ 2 := by norm_num
  have hd16 : ¬ 97 ∣ 16 := by norm_num
  have hd1 : ¬ 97 ∣ 1 := by norm_num
  have hd8 : ¬ 97 ∣ 8 := by norm_num
  have hd4 : ¬ 97 ∣ 4 := by norm_num
  have hgs : ∀ g ∈ [2, 16], ¬ 97 ∣ g := by simp [hd2, hd16]
  have hgs' : ∀ g ∈ [1, 8], ¬ 97 ∣ g := by simp [hd1, hd8]
  have hχ : ∀ χ : DirichletCharacter ℂ 97, S.IsStrange 97 χ →
      ([2, 16].map fun g : ℕ => χ (g : ZMod 97)).sum =
        ([1, 8].map fun g : ℕ => χ (g : ZMod 97)).sum := by
    intro χ hχ
    have h8 := strange97_eight S hχ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h8' : χ ((8 : ℕ) : ZMod 97) = -1 := by rw [Nat.cast_ofNat]; exact h8
    rw [zmod97_16, map_mul, h8, Nat.cast_one, map_one, h8']
    ring
  have hfin := alphaH_finite S.lem_finite_gen hp h5 (gs := [2, 16]) (gs' := [1, 8]) rfl hgs hgs'
    hχ
  have hZ2 : ([2, 16].map fun g => (R.Zfull w).map (F.dia g)).sum =
      ([1, 8].map fun g => (R.Zfull w).map (F.dia g)).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hZ,
      Multiset.map_singleton]
    rw [hy2, show (16 : ℕ) = 8 * 2 by norm_num, hF.dia_mul hp h5 8 2 _ hd8 hd2, hy2,
      hF.dia_one hp h5]
  have hgon : [2, 16].length * (d + F.divDeg (R.Cprime w)) < S.gon 97 := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound 97 hp h5
    have h3 : F.divDeg (R.Zfull w) = 16 := by
      have hy16 : F.deg y.val = 16 := hy.2
      rw [hZ]; simp [F2Model.divDeg, hy16]
    simp only [List.length_cons, List.length_nil]
    omega
  have key := stabgen_trace S hX hR hp h5 (gs := [2, 16]) (gs' := [1, 8]) rfl hgs hgs' hfin w
    hZ2 hgon
  simp only [actD_cons, actD_nil, add_zero, map_dia_one S.geom hp h5] at key
  set x := X.pt w
  have hn : X.deg x ∣ d := hX.pt_deg_dvd w
  have hn1 := hX.deg_pos x
  have hnd : X.deg x ≤ d := Nat.le_of_dvd (by omega) hn
  have hnc := hX.pt_not_cusp w
  have hx : x ∈ (X.trace w).map (X.dia 2) + (X.trace w).map (X.dia 16) := by
    rw [key]; exact Multiset.mem_add.mpr (Or.inl (pt_mem_trace hX w))
  have h8x : X.dia 8 x ∈ (X.trace w).map (X.dia 2) + (X.trace w).map (X.dia 16) := by
    rw [key]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (pt_mem_trace hX w)))
  have hord : ∀ a, ¬ 97 ∣ a → X.dia a x = x → ordDelta 97 a ∣ X.deg x := fun a ha hfix =>
    orbits S.geom hp h5 ha ⟨x, hnc, rfl, hfix⟩ (by omega)
  obtain ⟨o2, o4, o8, o16⟩ := ord_97
  rcases Multiset.mem_add.mp hx with h | h
  · -- `⟨2⟩ x = x`: `24 ∣ n`
    have := hord 2 hd2 (eq_of_mem_map_trace w h).symm
    rw [o2] at this
    omega
  · have hx16 := (eq_of_mem_map_trace w h).symm
    have h6 := hord 16 hd16 hx16
    rw [o16] at h6
    rcases Multiset.mem_add.mp h8x with h' | h'
    · -- `⟨8⟩ x = ⟨2⟩ x`, so `⟨4⟩ x = x`: `12 ∣ n`, `n = 12 ∣ d`
      have h82 := eq_of_mem_map_trace w h'
      have hx4 : X.dia 4 x = x := by
        apply dia_injective S.geom hp h5 hd2
        rw [← S.geom.dia_mul_cl hp h5 hd2 hd4]
        exact h82
      have := hord 4 hd4 hx4
      rw [o4] at this
      have h12 : X.deg x = 12 := by omega
      rw [h12] at hn
      omega
    · -- `⟨8⟩ x = ⟨16⟩ x = x`: `8 ∣ n` and `6 ∣ n`
      have h816 := eq_of_mem_map_trace w h'
      rw [hx16] at h816
      have := hord 8 hd8 h816
      rw [o8] at this
      omega


end AppsSec

/-! ## `prop:cusps` (the parts by `lem:finite`, `lem:stab` and the descent
step) and `no_generic_o8_ss7`

* `cusps_J_finite`: `prop:cusps` for `p ∈ {41, 47, 59, 71}` (`J₁(p)(ℚ)` finite, `lem:torsion` d),
  `lem:closed`).
* `cusps_97`: `prop:cusps` for `p = 97`, `d ∉ {16, 20}` (`lem:stab` with `h = σ^{12} = ⟨64⟩`).
* `cusps_101`: `prop:cusps` for `p = 101` (`lem:stab` with `h = σ^{10} = ⟨14⟩`, then the descent
  step of `prop:subcover`, track C's `subcover_descent`, with `σ = ⟨2⟩`, `u = σ⁵ = ⟨32⟩`).
* `prop_cusps_of`: the field `prop_cusps` of `LocalInputs2` from these and the remaining
  formal-immersion cases (`p ∈ {37, 43, 61, 67}` and `(d, p) ∈ {(16, 97), (20, 97)}`), which stay
  an input (`PropCuspsFI`).
* `no_generic_o8_ss7_of`: the field `no_generic_o8_ss7` (`lem:stab` with `h = ⟨128⟩`, the element of
  order `2` of `Δ(113)`; `2 ∣ c = 7` is false).
-/

section CuspsSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- If `Z = 0`, the reduction of the closed point `x` of `w` is supported on the `𝔽₂`-rational
cusps, so `x̄ = C̄` for a divisor `C` of rational cusps. -/
theorem red_eq_lift_of_Z_zero (hX : X1Link X) {RC : RatCusps X} {p : ℕ}
    (hRC : RatCuspLink RC R p) {d : ℕ} (w : PointOfOrder d p) (h0 : R.Zfull w = 0) :
    ∃ C : Multiset (X.Cl p), (∀ c ∈ C, RC.IsRat c) ∧ R.red (X.pt w) = C.bind R.red := by
  have h := R.Zfull_eq_nsmul w
  rw [h0] at h
  have hm := trace_mult_pos hX w
  have hf : (R.red (X.pt w)).filter (fun y => F.kind y ≠ FKind.ratCusp) = 0 := by
    by_contra hne
    have := congrArg Multiset.card h
    rw [Multiset.card_nsmul, Multiset.card_zero] at this
    have hc : 0 < Multiset.card ((R.red (X.pt w)).filter fun y => F.kind y ≠ FKind.ratCusp) :=
      Multiset.card_pos.mpr hne
    have : 0 < d / X.deg (X.pt w) * Multiset.card
        ((R.red (X.pt w)).filter fun y => F.kind y ≠ FKind.ratCusp) := Nat.mul_pos hm hc
    omega
  have hall : ∀ y ∈ R.red (X.pt w), F.kind y = FKind.ratCusp := by
    intro y hy
    by_contra hne
    have : y ∈ (R.red (X.pt w)).filter (fun y => F.kind y ≠ FKind.ratCusp) :=
      Multiset.mem_filter.mpr ⟨hy, hne⟩
    rw [hf] at this
    simp at this
  obtain ⟨C, hC, hCred⟩ := exists_lift hRC _ hall
  exact ⟨C, hC, hCred.symm⟩

/-! ## `p ∈ {41, 47, 59, 71}` -/

/-- `prop:cusps` for `p ∈ {41, 47, 59, 71}`: `J₁(p)(ℚ)` is finite (`lem:finite`), so `[D - C]` is
torsion, its reduction is `0`, so it is `0` (`lem:torsion` d)), and `D = C` (`lem:closed`,
`d < gon`), which is impossible. -/
theorem cusps_J_finite (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {d p : ℕ}
    (hl : IsLocal d p) (hp4 : p ∈ ([41, 47, 59, 71] : List ℕ)) (w : PointOfOrder d p)
    (h0 : R.Zfull w = 0) : False := by
  have hb := isLocal_bounds hl
  have hdd := mem_degs hl
  have hp : p.Prime ∧ 5 ≤ p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
    rcases hp4 with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨hp, h5⟩ := hp
  have hRC := S.ratCusp p hp h5
  have hRa := RedLink.toAt hR p
  have hRP := S.redPic p hp h5
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun y hy => (Multiset.mem_filter.mp hy).2)
  set D := X.trace w
  have hDdeg : X.divDeg D = d := hX.trace_deg w
  have hCdeg : X.divDeg C = d := by
    rw [← divDeg_bind_red hRa C, hCred]
    have := Cprime_deg hX hR w
    rw [h0] at this
    simpa [F2Model.divDeg] using this
  set T := S.P.divCls D - S.P.divCls C
  have hTJ : T ∈ S.P.J p := by
    change S.P.pdeg p T = 0
    rw [map_sub, S.pic.pdeg_divCls hp h5, S.pic.pdeg_divCls hp h5, hDdeg, hCdeg, sub_self]
  have htor := isOfFinAddOrder_of_J_finite S.P (S.J1_finite p hp4) hTJ
  have hred : S.RP.redP p T = 0 := by
    rw [map_sub, redP_divCls hRP, redP_divCls hRP, hCred]
    change S.RP.divClsF (R.Dbar w) - _ = 0
    rw [R.Dbar_eq, h0, zero_add, sub_self]
  have hT0 := hRP.red_inj T hTJ htor hred
  have hgon : d < S.gon p := by
    have hg := S.gon_bound p hp h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
    rcases hp4 with rfl | rfl | rfl | rfl
    · rw [degs_41] at hdd; rw [S.gon_41]; simp at hdd; omega
    · rw [degs_47] at hdd; rw [S.gon_47]; simp at hdd; omega
    · omega
    · omega
  have heq := S.closed hp h5 D C (hDdeg.trans hCdeg.symm) (sub_eq_zero.mp hT0)
    (by rw [hDdeg]; exact hgon)
  have hmem : X.pt w ∈ C := by rw [← heq]; exact pt_mem_trace hX w
  exact hX.pt_not_cusp w (hRC.rat_cusp _ (hCrat _ hmem))

/-! ## `p = 97` -/

theorem zmod97_64 : ((64 : ℕ) : ZMod 97) = ((5 : ℕ) : ZMod 97) ^ 12 := by decide

theorem ord_97_64 : ordDelta 97 64 = 4 := by decide

/-- The strange characters modulo `97` are trivial at `h = σ^{12} = ⟨64⟩`, so `(h - 1) J₁(97)(ℚ)`
is finite. -/
theorem diamondFinite_97_64 (S : StabInputs X F R) : S.P.DiamondFinite 97 64 := by
  have hp : (97 : ℕ).Prime := by norm_num
  have hχ : ∀ χ : DirichletCharacter ℂ 97, S.IsStrange 97 χ →
      ([64].map fun g : ℕ => χ (g : ZMod 97)).sum = ([1].map fun g : ℕ => χ (g : ZMod 97)).sum := by
    intro χ hχ
    have h8 := strange97_eight S hχ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [zmod97_64, map_pow, Nat.cast_one, map_one, show (12 : ℕ) = 6 * 2 by norm_num, pow_mul,
      ← map_pow, ← zmod97_8, h8]
    norm_num
  exact diamondFinite_of_alphaH S.picDia hp (by norm_num) (alphaH_finite S.lem_finite_gen hp
    (by norm_num) (gs := [64]) (gs' := [1]) rfl (by simp) (by simp) hχ)

/-- `prop:cusps` for `p = 97` and `d ∉ {16, 20}`: with `h = σ^{12} = ⟨64⟩` of order `4`,
`2d ≤ 44 < gon`, `lem:stab` gives `4 ∣ [ℚ(x):ℚ] ∣ d`, so `d ∈ {16, 20}` by Table 4. -/
theorem cusps_97 (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {d : ℕ}
    (hl : IsLocal d 97) (hd : d ≠ 16 ∧ d ≠ 20) (w : PointOfOrder d 97) (h0 : R.Zfull w = 0) :
    False := by
  have hp : (97 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 97 := by norm_num
  have hdd := mem_degs hl
  rw [degs_97] at hdd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
  have hgon : d + F.divDeg (R.Cprime w) < S.gon 97 := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound 97 hp h5
    omega
  have hn : X.deg (X.pt w) ≤ d := Nat.le_of_dvd (by omega) (hX.pt_deg_dvd w)
  have key := stab_dvd_deg S.pic S.picDia S.geom hX (RedLink.toAt hR 97) (S.ratCusp 97 hp h5)
    (S.redPic 97 hp h5) S.closed hp h5 (a := 64) (by norm_num) (diamondFinite_97_64 S) w
    (by rw [h0]; rfl) hgon (by omega)
  rw [ord_97_64] at key
  have h4 : 4 ∣ d := key.trans (hX.pt_deg_dvd w)
  omega

/-! ## `p = 101` -/

theorem zmod101_14 : ((14 : ℕ) : ZMod 101) = ((2 : ℕ) : ZMod 101) ^ 10 := by decide

theorem zmod101_32 : ((32 : ℕ) : ZMod 101) = ((2 : ℕ) : ZMod 101) ^ 5 := by decide

theorem zmod101_64 : ((64 : ℕ) : ZMod 101) = ((2 : ℕ) : ZMod 101) * ((2 : ℕ) : ZMod 101) ^ 5 := by
  decide

theorem ord_101 : ordDelta 101 14 = 5 ∧ ordDelta 101 2 = 50 := by decide

/-- The strange characters modulo `101` (of order `10`) take the value `-1` at `σ⁵ = 32`
(`σ = 2` generates `Δ(101)`). -/
theorem strange101_two (S : StabInputs X F R) {χ : DirichletCharacter ℂ 101}
    (hχ : S.IsStrange 101 χ) : χ ((2 : ℕ) : ZMod 101) ^ 5 = -1 := by
  have : Fact (101 : ℕ).Prime := ⟨by norm_num⟩
  have hord : orderOf χ = 2 * 5 := by
    have h1 := S.strange_order (by norm_num) (by norm_num) hχ
    have hl : (strangeRaw.lookup 101).getD [] = [10] := by decide
    rw [hl] at h1; simpa using h1
  have hgen := gen_surj_check (10, 101, 5, 2, 2, 5) (by simp [subcoverData])
  exact pow_e_eq_neg_one (p := 101) (g := 2) (e := 5) (by norm_num) hgen
    (S.strange_even 101 χ hχ) hord (by norm_num)

/-- `prop:cusps` for `p = 101`: with `h = σ^{10} = ⟨14⟩` of order `5` (trivial on the strange
characters, of order `10`), `2d ≤ 44 < gon`, `lem:stab` gives `5 ∣ n = [ℚ(x):ℚ]`, so `n ≤ 20`;
then the descent step of `prop:subcover` (track C's `subcover_descent`, `lem:stabgen` with
`α = (σ - 1)(1 + σ⁵)`, `σ = ⟨2⟩`; `4n ≤ 80 < gon`) gives `50 = ord(σ) ≤ 2n ≤ 40`. -/
theorem cusps_101 (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {d : ℕ}
    (hl : IsLocal d 101) (w : PointOfOrder d 101) (h0 : R.Zfull w = 0) : False := by
  have hp : (101 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 101 := by norm_num
  have hb := isLocal_bounds hl
  have hRC := S.ratCusp 101 hp h5
  have hRa := RedLink.toAt hR 101
  have hRP := S.redPic 101 hp h5
  have hg101 := S.gon_bound 101 hp h5
  -- `lem:stab` with `h = ⟨14⟩`
  have hχ14 : ∀ χ : DirichletCharacter ℂ 101, S.IsStrange 101 χ →
      ([14].map fun g : ℕ => χ (g : ZMod 101)).sum =
        ([1].map fun g : ℕ => χ (g : ZMod 101)).sum := by
    intro χ hχ
    have h2 := strange101_two S hχ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [zmod101_14, map_pow, Nat.cast_one, map_one, show (10 : ℕ) = 5 * 2 by norm_num, pow_mul,
      h2]
    norm_num
  have hfin14 : S.P.DiamondFinite 101 14 :=
    diamondFinite_of_alphaH S.picDia hp h5 (alphaH_finite S.lem_finite_gen hp h5
      (gs := [14]) (gs' := [1]) rfl (by simp) (by simp) hχ14)
  have hgon : d + F.divDeg (R.Cprime w) < S.gon 101 := by
    have h1 := Cprime_deg hX hR w
    omega
  have hn : X.deg (X.pt w) ≤ d := Nat.le_of_dvd (by omega) (hX.pt_deg_dvd w)
  have hn1 := hX.deg_pos (X.pt w)
  have key := stab_dvd_deg S.pic S.picDia S.geom hX hRa hRC hRP S.closed hp h5 (a := 14)
    (by norm_num) hfin14 w (by rw [h0]; rfl) hgon (by omega)
  rw [ord_101.1] at key
  have hn20 : X.deg (X.pt w) ≤ 20 := by omega
  -- the descent step with `σ = ⟨2⟩`, `u = ⟨32⟩`
  have halpha : (alphaP S.P 101 2 32 '' S.P.J 101).Finite := by
    have hχ : ∀ χ : DirichletCharacter ℂ 101, S.IsStrange 101 χ →
        ([2, 64].map fun g : ℕ => χ (g : ZMod 101)).sum =
          ([1, 32].map fun g : ℕ => χ (g : ZMod 101)).sum := by
      intro χ hχ
      have h2 := strange101_two S hχ
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [zmod101_64, zmod101_32, map_mul, map_pow, h2, Nat.cast_one, map_one]
      ring
    have hfin := alphaH_finite S.lem_finite_gen hp h5 (gs := [2, 64]) (gs' := [1, 32]) rfl
      (by simp) (by simp) hχ
    have heq : ⇑(alphaH S.P 101 [2, 64] [1, 32]) = alphaP S.P 101 2 32 := by
      funext c
      simp only [alphaH, sumH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, alphaP]
      rw [show (64 : ℕ) = 2 * 32 by norm_num, S.picDia.diaP_mul hp h5 2 32 c (by norm_num)
        (by norm_num), S.picDia.diaP_one hp h5]
      abel
    rwa [heq] at hfin
  obtain ⟨C, hC, hred⟩ := red_eq_lift_of_Z_zero hX hRC w h0
  have hdesc := subcover_descent S.geom S.pic hRa hRC hRP S.closed hp h5 (g := 2) (v := 32)
    (by norm_num) (by norm_num) halpha (hX.pt_not_cusp w) (by omega) hC hred
  rw [ord_101.2] at hdesc
  omega

/-! ## `prop_cusps` -/

/-- The formal-immersion part of `prop:cusps` (`lem:fi` b) with the computations of
`formal_immersion.json` and `degree20/check_fi.log`): for `p ∈ {37, 43, 61, 67}` and for
`(d, p) ∈ {(16, 97), (20, 97)}`, `Z ≠ 0`. This is the part of the Stage 1 field `prop_cusps` that
is not derived here. -/
def PropCuspsFI (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ {d p : ℕ}, IsLocal d p → (p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ (p = 97 ∧ (d = 16 ∨ d = 20))) →
    ∀ w : PointOfOrder d p, (toLocalModel X F R E).Z w ≠ 0

/-- The primes of `prop:cusps`. -/
theorem cusps_primes : ∀ p ∈ allLocalPrimes, ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101) →
    p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ p ∈ ([41, 47, 59, 71] : List ℕ) ∨ p = 97 ∨ p = 101 := by
  decide

/-- **The field `prop_cusps` of `LocalInputs2`**, from `StabInputs` and the formal-immersion part
`PropCuspsFI` (the split of the pairs is proved). -/
theorem prop_cusps_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (fi : PropCuspsFI X F R E) :
    ∀ {d p : ℕ}, IsLocal d p → ((p ≤ 71 ∧ p ≠ 53) ∨ p = 97 ∨ p = 101) →
      ∀ w : PointOfOrder d p, (toLocalModel X F R E).Z w ≠ 0 := by
  intro d p hl hpr w hZ
  have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
  rcases cusps_primes p (mem_allLocalPrimes hl) hpr with h | h | h | h | h | h | h
  · exact fi hl (Or.inl h) w hZ
  · exact fi hl (Or.inr (Or.inl h)) w hZ
  · exact fi hl (Or.inr (Or.inr (Or.inl h))) w hZ
  · exact fi hl (Or.inr (Or.inr (Or.inr (Or.inl h)))) w hZ
  · exact cusps_J_finite S hX hR hl h w h0
  · subst h
    by_cases hd : d = 16 ∨ d = 20
    · exact fi hl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hd⟩)))) w hZ
    · exact cusps_97 S hX hR hl (by omega) w h0
  · subst h
    exact cusps_101 S hX hR hl w h0

/-! ## `no_generic_o8_ss7` -/

theorem ord_113_128 : ordDelta 113 128 = 2 := by decide

/-- **The field `no_generic_o8_ss7` of `LocalInputs2`**: for a point of order `113` over a number
field of degree `22`, `Z` is not a generic `O₈` (a point `x` of the orbit of census source `3`)
plus one `SS₇` `y`.

Proof (the archive's `H₂`-invariance argument, `degree22/support_coverage.json`, case 351):
`h = ⟨128⟩ = ⟨2⟩^7` has order `2` in `Δ(113)`; it fixes `x` ((F) `StabFix.gen8`, with the
diamond action commuting, (M)) and `y` (`lem:frob2`), so `hZ = Z`; `113` is not strange and
`d + c ≤ 44 < gon`, so `ord(h) = 2` divides `c = 22 - 8 - 7 = 7` (`lem:stab`), which is false. The
degree `8` of `x` is the census degree of source `3` (`census113`). -/
theorem no_generic_o8_ss7_of (S : StabInputs X F R) (E : ExcSets F) {H : HeckeF2 F}
    {rep113 : ℕ → F.Pt 113} (hC : Census113Link F H E rep113) (SF : StabFix F E rep113)
    (hX : X1Link X) (hR : RedLink R) : NoGenericO8SS7 R rep113 := by
  intro w ⟨x, y, ⟨a, ha, hxa⟩, hyk, hyd, hZ⟩
  have hp : (113 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 113 := by norm_num
  have hF := S.fdia
  have ha' : ¬ 113 ∣ a := fun h => by
    have := Nat.Coprime.coprime_dvd_left h ha
    norm_num at this
  have h128 : ¬ 113 ∣ 128 := by norm_num
  have hx : F.dia 128 x = x := by
    rw [hxa, ← hF.dia_mul hp h5 _ _ _ h128 ha', mul_comm, hF.dia_mul hp h5 _ _ _ ha' h128,
      SF.gen8]
  have hy : F.dia 128 y = y := by
    have := hF.pow_fix hp h5 (by norm_num) (S.frob2 hp h5 y (Or.inl hyk)) 7
    rwa [show (2 : ℕ) ^ 7 = 128 by norm_num] at this
  have hZfix : (R.Zfull w).map (F.dia 128) = R.Zfull w := by
    rw [hZ]; simp [hx, hy]
  have hxdeg : F.deg x = 8 := by
    obtain ⟨-, -, -, -, h3, h3n, -⟩ := Level113.check
    rw [hxa, hC.deg_dia a ha, hC.rep_deg 3 (by norm_num) h3n, h3]
  have hc : F.divDeg (R.Cprime w) = 7 := by
    have h1 := Cprime_deg hX hR w
    have h2 : F.divDeg (R.Zfull w) = 15 := by
      rw [hZ]; simp [F2Model.divDeg, hxdeg, hyd]
    omega
  have hnone : (strangeRaw.lookup 113).getD [] = [] := by decide
  have hgon : 22 + F.divDeg (R.Cprime w) < S.gon 113 := by
    have := S.gon_bound 113 hp h5
    omega
  have key := stab_dvd_c S.pic S.picDia S.geom hX (RedLink.toAt hR 113) (S.ratCusp 113 hp h5)
    (S.redPic 113 hp h5) S.closed hp h5 h128
    (S.diamondFinite_not_strange hp h5 (by norm_num) hnone h128) w hZfix hgon
  rw [ord_113_128, hc] at key
  omega


end CuspsSec

/-! ## the `lem:stab` cases of `prop:37`

The field `prop_37_Z` of `LocalInputs2` (the Section 6 content of `prop:37`) is split:
* proved here by `lem:stab` (the proof of `prop:37`, `gon_ℚ X₁(37) = 18`, `37` not strange):
  `Z = O₆` (`h = ⟨8⟩` of order `6`, `c = d - 6 ∈ {3, 5}`), `d = 11` and `Z ∈ O₉ ∪ SS₉`
  (`h = ⟨4⟩` of order `9`, `c = 2`), `d = 11` and `Z` in the first orbit of `O₁₀` (`h = ⟨6⟩` of
  order `2`, `c = 1`);
* for `d = 9` and `Z ∈ O₉ ∪ SS₉`, `lem:stab` gives `hD = D` (`h = ⟨4⟩`, `c = 0`), so the closed point
  of the witness is fixed by `⟨4⟩`;
* kept as an input (`Prop37Rest`): for `d = 9`, the closed point is not fixed by `⟨4⟩` (the paper's
  argument via the rational points of `X₀(37)` [MSD] and the reduction at `5`, a statement in
  characteristic `0`), and `d = 11` with `Z` in the second orbit of `O₁₀` (the formal immersion
  `audit11/decic37_jets.m`).

`prop_37_Z_of` proves the field from `StabInputs`, `StabFix` and `Prop37Rest`.
-/

section P37Sec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- `lem:stab` for `Z = {y}` with `h y = y`: `ord(h) ∣ c = d - deg y`. -/
theorem stab_single (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {p a : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (hfin : S.P.DiamondFinite p a) {d : ℕ}
    (w : PointOfOrder d p) {y : F.Pt p} (hZ : R.Zfull w = {y}) (hy : F.dia a y = y)
    (hgon : d + (d - F.deg y) < S.gon p) : ordDelta p a ∣ d - F.deg y := by
  have hc : F.divDeg (R.Cprime w) = d - F.deg y := by
    have h1 := Cprime_deg hX hR w
    have hz : F.divDeg (R.Zfull w) = F.deg y := by rw [hZ]; simp [F2Model.divDeg]
    omega
  have key := stab_dvd_c S.pic S.picDia S.geom hX (RedLink.toAt hR p) (S.ratCusp p hp h5)
    (S.redPic p hp h5) S.closed hp h5 ha hfin w (by rw [hZ]; simp [hy]) (by rw [hc]; exact hgon)
  rwa [hc] at key

theorem ord_37 : ordDelta 37 8 = 6 ∧ ordDelta 37 4 = 9 ∧ ordDelta 37 6 = 2 := by decide

/-- The parts of `prop:37` not proved here.
* `d = 9`: the closed point `x` of a point of order `37` over a number field of degree `9` is not
  fixed by `⟨4⟩` (the proof of `prop:37` after "`hD = D`": by `lem:orbits` the support of `D` is
  one orbit of `⟨4⟩`, so the image of `D` on `X₀(37)` is a non-cuspidal rational point (track C's
  `single_orbit`); (E) [MSD]: its `j`-invariant is `-7·11³` or `-7·137³·2083³`; and the paper's
  argument at a place above `5` with odd ramification index, as in `lem:onecusp`). A statement in
  characteristic `0` only: the reduction, the census and Table 7 no longer occur in it; `lem:stab`
  reduces `Z ∈ O₉ ∪ SS₉` to it (`prop_37_Z_of`).
* `d = 11`: `Z` is not in the second orbit of `O₁₀` (`lem:fi` b) with `audit11/decic37.m`,
  `audit11/decic37_jets.m`). -/
def Prop37Rest (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  (∀ w : PointOfOrder 9 37, X.dia 4 (X.pt w) ≠ X.pt w) ∧
  (∀ w : PointOfOrder 11 37, ¬ IsOne (toLocalModel X F R E).O10b_37 ((toLocalModel X F R E).Z w))

/-- **The field `prop_37_Z` of `LocalInputs2`** from `StabInputs`, `StabFix` and `Prop37Rest`
(the split of the cases is proved). -/
theorem prop_37_Z_of (S : StabInputs X F R) (E : ExcSets F) {rep113 : ℕ → F.Pt 113}
    (SF : StabFix F E rep113) (hX : X1Link X) (hR : RedLink R) (rest : Prop37Rest X F R E) :
    ∀ {d : ℕ}, (d = 9 ∨ d = 11) → ∀ w : PointOfOrder d 37,
      ¬ (toLocalModel X F R E).table7 d 37 ((toLocalModel X F R E).Z w) := by
  intro d hd w ht
  have hp : (37 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 37 := by norm_num
  have hnone : (strangeRaw.lookup 37).getD [] = [] := by decide
  have hfin : ∀ a, ¬ 37 ∣ a → S.P.DiamondFinite 37 a := fun a ha =>
    S.diamondFinite_not_strange hp h5 (by norm_num) hnone ha
  obtain ⟨o8, o4, o6⟩ := ord_37
  have hg := S.gon_37
  -- `⟨4⟩` fixes `SS₉` (`lem:frob2`)
  have hss : ∀ y : NR F 37, y ∈ (toLocalModel X F R E).SS 37 9 →
      F.dia 4 y.val = y.val ∧ F.deg y.val = 9 := by
    intro y hy
    have h2 := S.frob2 hp h5 y.val (Or.inl (kind_of_toKind_ss hy.1))
    have h4 := S.fdia.pow_fix hp h5 (by norm_num) h2 2
    exact ⟨by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num] at h4, hy.2⟩
  -- the `O₉`/`SS₉` case: for `d = 11`, `9 ∣ c = 2`; for `d = 9`, `hD = D` (`lem:stab`)
  have case9 : ∀ y : NR F 37, F.dia 4 y.val = y.val → F.deg y.val = 9 →
      R.Zfull w = {y.val} → False := by
    intro y hy4 hy9 hZ
    rcases hd with rfl | rfl
    · have hc : F.divDeg (R.Cprime w) = 0 := by
        have h1 := Cprime_deg hX hR w
        rw [hZ, divDeg_one, hy9] at h1
        omega
      obtain ⟨hD, -⟩ := stab S.pic S.picDia S.geom hX (RedLink.toAt hR 37) (S.ratCusp 37 hp h5)
        (S.redPic 37 hp h5) S.closed hp h5 (a := 4) (by norm_num) (hfin 4 (by norm_num)) w
        (by rw [hZ]; simp [hy4]) (by rw [hc, hg]; norm_num)
      exact rest.1 w (fix_pt_of_trace hX w hD)
    · have := stab_single S hX hR hp h5 (by norm_num) (hfin 4 (by norm_num)) w hZ hy4
        (by rw [hy9, hg]; norm_num)
      rw [o4, hy9] at this
      norm_num at this
  rcases ht with ⟨-, h | h | h⟩ | ⟨h11, h | h⟩
  · -- `Z = O₆`: `6 ∣ d - 6`
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    obtain ⟨hy8, hy6⟩ := SF.o6 _ hy
    have := stab_single S hX hR hp h5 (by norm_num) (hfin 8 (by norm_num)) w hZ hy8
      (by rw [hy6, hg]; omega)
    rw [o8, hy6] at this
    omega
  · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    exact case9 y (SF.o9 _ hy).1 (SF.o9 _ hy).2 hZ
  · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    exact case9 y (hss y hy).1 (hss y hy).2 hZ
  · -- `d = 11`, first orbit of `O₁₀`: `2 ∣ 1`
    subst h11
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    obtain ⟨hy6, hy10⟩ := SF.o10a _ hy
    have := stab_single S hX hR hp h5 (by norm_num) (hfin 6 (by norm_num)) w hZ hy6
      (by rw [hy10, hg]; norm_num)
    rw [o6, hy10] at this
    norm_num at this
  · subst h11
    exact rest.2 w h


end P37Sec

/-! ## the `lem:stab` cases of `prop:43` and `prop:61`

* `prop:43` (`gon_ℚ X₁(43) = 24`, `43` not strange): `Z = O₁₂` or `Z ∈ O₁₅` (`h = ⟨37⟩` of order
  `3`, `c ∈ {1, 4}`), `Z ∈ {SS₁₄, 2SS₇, 2NC₇, SS₇ + NC₇}` (`h = ⟨2⟩` of order `7`, `lem:frob2`,
  `c = 2`); for `d = 13` the divisors of degree `> 13` are excluded by degree. Kept as an input
  (`Prop43Rest`): `d = 16`, `Z = O₁₄` (the formal immersion of `degree16/known43_cot.m`).
* `prop:61` (`gon ≥ 31`, `h = ⟨3⟩ = ⟨2⟩^6` of order `5`, trivial on the strange characters of
  order `6`): `Z = SS₁₅` with `d ≥ 16` (`c = d - 15`), `Z ∈ {SS₂₀, O₂₀}` (`d ∈ {21, 22}` by degree,
  `c = d - 20`); `⟨3⟩` fixes the supersingular points by `lem:frob2` (`3 ≡ 2^6 mod 61`) and `O₂₀`
  by (F) `StabFix.o20_61`; and `d = 15`, `Z = SS₁₅` (`prop61_d15`: `lem:stabgen` with `C = 0`,
  `k = 2`, `α = (σ - 1)(1 + σ^{15})`, `lem:orbits`, track C's `single_orbit` and Mazur's theorem
  on `X₀(61)`). So `prop_61` is proved in full.
-/

section P43_61Sec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-! ## `prop:43` -/

theorem ord_43 : ordDelta 43 37 = 3 ∧ ordDelta 43 2 = 7 := by decide

/-- The case of `prop:43` not proved here: `d = 16`, `Z ∈ O₁₄` (`lem:fi` b) with the computation
`degree16/known43_cot.m`, the explicit point of `degree16/lift43_14.m`). -/
def Prop43Rest (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ w : PointOfOrder 16 43, ¬ IsOne (toLocalModel X F R E).O14_43 ((toLocalModel X F R E).Z w)

/-- **The field `prop_43` of `LocalInputs2`** from `StabInputs`, `StabFix` and `Prop43Rest`. -/
theorem prop_43_of (S : StabInputs X F R) (E : ExcSets F) {rep113 : ℕ → F.Pt 113}
    (SF : StabFix F E rep113) (hX : X1Link X) (hR : RedLink R) (rest : Prop43Rest X F R E) :
    ∀ {d : ℕ}, (d = 13 ∨ d = 16) → ∀ w : PointOfOrder d 43,
      ¬ (toLocalModel X F R E).entries43 ((toLocalModel X F R E).Z w) := by
  intro d hd w hent
  have hp : (43 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 43 := by norm_num
  have hnone : (strangeRaw.lookup 43).getD [] = [] := by decide
  have hfin : ∀ a, ¬ 43 ∣ a → S.P.DiamondFinite 43 a := fun a ha =>
    S.diamondFinite_not_strange hp h5 (by norm_num) hnone ha
  obtain ⟨o37, o2⟩ := ord_43
  have hg := S.gon_43
  have hle := RedModel.Zfull_deg_le hX hR w
  -- `⟨2⟩` fixes the supersingular points and the non-rational cusps (`lem:frob2`)
  have h2 : ∀ z : NR F 43, toKind (F.kind z.val) = Kind.supersingular ∨
      toKind (F.kind z.val) = Kind.nonRationalCusp → F.dia 2 z.val = z.val := by
    intro z hz
    apply S.frob2 hp h5
    rcases hz with hz | hz
    · exact Or.inl (kind_of_toKind_ss hz)
    · exact Or.inr (kind_of_toKind_nc hz z.property)
  -- the four divisors fixed by `⟨2⟩` of degree `14`
  have case2 : ∀ y z : NR F 43, F.dia 2 y.val = y.val → F.dia 2 z.val = z.val →
      F.deg y.val = 7 → F.deg z.val = 7 → R.Zfull w = {y.val, z.val} → False := by
    intro y z hy hz hy7 hz7 hZ
    have hk : F.divDeg (R.Zfull w) = 14 := by rw [hZ, divDeg_pair, hy7, hz7]
    rcases hd with rfl | rfl
    · omega
    · have := stab_Z S hX hR hp h5 (by norm_num) (hfin 2 (by norm_num)) w
        (by rw [hZ]; simp [hy, hz]) hk (by rw [hg]; norm_num)
      rw [o2] at this
      norm_num at this
  rcases hent with h | h | h | h | h | h | h
  · -- `O₁₂`: `3 ∣ d - 12`
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    obtain ⟨hy37, hy12⟩ := SF.o12_43 _ hy
    have := stab_Z S hX hR hp h5 (by norm_num) (hfin 37 (by norm_num)) w (by rw [hZ]; simp [hy37])
      (by rw [hZ, divDeg_one, hy12]) (by rw [hg]; omega)
    rw [o37] at this
    omega
  · -- `O₁₄`
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    rcases hd with rfl | rfl
    · have := SF.o14_43_deg _ hy
      rw [hZ, divDeg_one, this] at hle
      omega
    · exact rest w h
  · -- `O₁₅`: `d = 16`, `3 ∣ 1`
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    obtain ⟨hy37, hy15⟩ := SF.o15_43 _ hy
    have hk : F.divDeg (R.Zfull w) = 15 := by rw [hZ, divDeg_one, hy15]
    rcases hd with rfl | rfl
    · omega
    · have := stab_Z S hX hR hp h5 (by norm_num) (hfin 37 (by norm_num)) w
        (by rw [hZ]; simp [hy37]) hk (by rw [hg]; norm_num)
      rw [o37] at this
      norm_num at this
  · -- `SS₁₄`: `d = 16`, `7 ∣ 2`
    obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    have hk : F.divDeg (R.Zfull w) = 14 := by rw [hZ, divDeg_one]; exact hy.2
    rcases hd with rfl | rfl
    · omega
    · have := stab_Z S hX hR hp h5 (by norm_num) (hfin 2 (by norm_num)) w
        (by rw [hZ]; simp [h2 y (Or.inl hy.1)]) hk (by rw [hg]; norm_num)
      rw [o2] at this
      norm_num at this
  · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
    exact case2 y z (h2 y (Or.inl hy.1)) (h2 z (Or.inl hz.1)) hy.2 hz.2 hZ
  · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
    exact case2 y z (h2 y (Or.inr hy.1)) (h2 z (Or.inr hz.1)) hy.2 hz.2 hZ
  · obtain ⟨y, hy, z, hz, hZ⟩ := Zfull_of_isPair w h
    exact case2 y z (h2 y (Or.inl hy.1)) (h2 z (Or.inr hz.1)) hy.2 hz.2 hZ

/-! ## `prop:61` -/

theorem ord_61 : ordDelta 61 3 = 5 := by decide

theorem zmod61_3 : ((3 : ℕ) : ZMod 61) = ((2 : ℕ) : ZMod 61) ^ 6 := by decide

theorem zmod61_two_ne : ((2 : ℕ) : ZMod 61) ≠ 0 := by decide

/-- `(⟨3⟩ - 1) J₁(61)(ℚ)` is finite: the strange characters modulo `61` have order `6`, so they
are trivial at `3 = 2^6`. -/
theorem diamondFinite_61_3 (S : StabInputs X F R) : S.P.DiamondFinite 61 3 := by
  have hp : (61 : ℕ).Prime := by norm_num
  have : Fact (61 : ℕ).Prime := ⟨hp⟩
  have hχ : ∀ χ : DirichletCharacter ℂ 61, S.IsStrange 61 χ →
      ([3].map fun g : ℕ => χ (g : ZMod 61)).sum = ([1].map fun g : ℕ => χ (g : ZMod 61)).sum := by
    intro χ hχ
    have hord : orderOf χ = 6 := by
      have h1 := S.strange_order hp (by norm_num) hχ
      have hl : (strangeRaw.lookup 61).getD [] = [6] := by decide
      rw [hl] at h1; simpa using h1
    have h6 : χ ^ 6 = 1 := by rw [← hord]; exact pow_orderOf_eq_one χ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hu : IsUnit ((2 : ℕ) : ZMod 61) := isUnit_iff_ne_zero.mpr zmod61_two_ne
    rw [zmod61_3, map_pow, ← MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0), h6,
      MulChar.one_apply hu, Nat.cast_one, map_one]
  exact diamondFinite_of_alphaH S.picDia hp (by norm_num) (alphaH_finite S.lem_finite_gen hp
    (by norm_num) (gs := [3]) (gs' := [1]) rfl (by simp) (by simp) hχ)

theorem ord_61_d15 : ordDelta 61 2 = 30 ∧ ordDelta 61 22 = 15 ∧ 61 ∉ mazurPrimes := by decide

set_option maxRecDepth 10000 in
/-- `2` generates `Δ(61)`: every class is `±2^k`. -/
theorem gen_61 : ∀ a < 61, 0 < a → ∃ k < 61, 2 ^ k % 61 = a ∨ (2 ^ k + a) % 61 = 0 := by decide

theorem zmod61_11 : ((11 : ℕ) : ZMod 61) = ((2 : ℕ) : ZMod 61) ^ 15 := by decide

theorem zmod61_22 : ((22 : ℕ) : ZMod 61) = ((2 : ℕ) : ZMod 61) * ((2 : ℕ) : ZMod 61) ^ 15 := by
  decide

/-- `prop:61` for `d = 15`, `Z = SS₁₅` (the last paragraph of the proof of `prop:61`): with
`σ = ⟨2⟩` (a generator of `Δ(61)`), `u = σ^{15} = ⟨11⟩`, `α = (σ - 1)(1 + u)`, `α J₁(61)(ℚ)` is
finite (the strange characters have order `6`, so `χ(u) = χ(σ)^{15} = -1`), `α` kills
`D̄ = SS₁₅` (`lem:frob2`: `⟨2⟩` fixes `SS₁₅`), `c = 0` and `2d = 30 < 31 ≤ gon`, so
`σ(D + uD) = D + uD` (`lem:stabgen`, `k = 2`, `C = 0`). For the closed point `x` of `D`
(`n = [ℚ(x):ℚ] ∣ 15`): `σ x = x` is impossible (`ord(σ) = 30`), so `σ u x = x`, `σu = ⟨22⟩` of
order `15`, and `n = 15` (`lem:orbits`); then the `15` geometric points of `x` form one orbit of
`⟨22⟩` and the image of `x` on `X₀(61)` is a non-cuspidal rational point (track C's `single_orbit`),
contradicting Mazur's theorem. (The paper argues with the full orbit of `Δ(61)` on the support of
`D + uD`; the case split above is the same freeness argument.) -/
theorem prop61_d15 (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) :
    ∀ w : PointOfOrder 15 61,
      ¬ IsOne ((toLocalModel X F R E).SS 61 15) ((toLocalModel X F R E).Z w) := by
  intro w hone
  have hp : (61 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 61 := by norm_num
  have : Fact (61 : ℕ).Prime := ⟨hp⟩
  have hF := S.fdia
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w hone
  have hy2 : F.dia 2 y.val = y.val := S.frob2 hp h5 _ (Or.inl (kind_of_toKind_ss hy.1))
  have hy11 : F.dia 11 y.val = y.val := by
    have h := hF.pow_fix hp h5 (by norm_num) hy2 15
    rwa [hF.dia_mod hp h5, show (2 : ℕ) ^ 15 % 61 = 11 by norm_num] at h
  have hy22 : F.dia 22 y.val = y.val := by
    rw [show (22 : ℕ) = 2 * 11 by norm_num, hF.dia_mul hp h5 2 11 _ (by norm_num) (by norm_num),
      hy11, hy2]
  have hχ : ∀ χ : DirichletCharacter ℂ 61, S.IsStrange 61 χ →
      ([2, 22].map fun g : ℕ => χ (g : ZMod 61)).sum =
        ([1, 11].map fun g : ℕ => χ (g : ZMod 61)).sum := by
    intro χ hχ
    have hord : orderOf χ = 2 * 3 := by
      have h1 := S.strange_order hp (by norm_num) hχ
      have hl : (strangeRaw.lookup 61).getD [] = [6] := by decide
      rw [hl] at h1; simpa using h1
    have h3 := pow_e_eq_neg_one (p := 61) (g := 2) (e := 3) (by norm_num) gen_61
      (S.strange_even 61 χ hχ) hord (by norm_num)
    have h15 : χ ((2 : ℕ) : ZMod 61) ^ 15 = -1 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, pow_mul, h3]; norm_num
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [zmod61_22, zmod61_11, map_mul, map_pow, h15, Nat.cast_one, map_one]
    ring
  have hfin := alphaH_finite S.lem_finite_gen hp h5 (gs := [2, 22]) (gs' := [1, 11]) rfl
    (by simp) (by simp) hχ
  have hZ2 : ([2, 22].map fun g => (R.Zfull w).map (F.dia g)).sum =
      ([1, 11].map fun g => (R.Zfull w).map (F.dia g)).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hZ,
      Multiset.map_singleton, hy2, hy22, hy11, hF.dia_one hp h5]
  have hgon : [2, 22].length * (15 + F.divDeg (R.Cprime w)) < S.gon 61 := by
    have h1 := Cprime_deg hX hR w
    have h2 := S.gon_bound 61 hp h5
    have h3 : F.divDeg (R.Zfull w) = 15 := by rw [hZ, divDeg_one]; exact hy.2
    simp only [List.length_cons, List.length_nil]
    omega
  have key := stabgen_trace S hX hR hp h5 (gs := [2, 22]) (gs' := [1, 11]) rfl (by simp)
    (by simp) hfin w hZ2 hgon
  simp only [actD_cons, actD_nil, add_zero, map_dia_one S.geom hp h5] at key
  set x := X.pt w
  have hn : X.deg x ∣ 15 := hX.pt_deg_dvd w
  have hn1 := hX.deg_pos x
  have hn15 : X.deg x ≤ 15 := Nat.le_of_dvd (by norm_num) hn
  have hnc := hX.pt_not_cusp w
  have hx : x ∈ (X.trace w).map (X.dia 2) + (X.trace w).map (X.dia 22) := by
    rw [key]; exact Multiset.mem_add.mpr (Or.inl (pt_mem_trace hX w))
  obtain ⟨o2, o22, hmaz⟩ := ord_61_d15
  rcases Multiset.mem_add.mp hx with h | h
  · have hfix := (eq_of_mem_map_trace w h).symm
    have := orbits S.geom hp h5 (by norm_num) ⟨x, hnc, rfl, hfix⟩ (by omega)
    rw [o2] at this
    omega
  · have hfix := (eq_of_mem_map_trace w h).symm
    have h15 := orbits S.geom hp h5 (by norm_num) ⟨x, hnc, rfl, hfix⟩ (by omega)
    rw [o22] at h15
    have hn15' : X.deg x = 15 := by omega
    have h0 := single_orbit S.geom S.quot hp h5 (a := 22) (by norm_num) ⟨x, hnc, hn15', hfix⟩
      (by norm_num) (by rw [o22])
    exact hmaz (S.mazur 61 hp h0)

/-- **The field `prop_61` of `LocalInputs2`** from `StabInputs` and `StabFix`. -/
theorem prop_61_of (S : StabInputs X F R) (E : ExcSets F) {rep113 : ℕ → F.Pt 113}
    (SF : StabFix F E rep113) (hX : X1Link X) (hR : RedLink R) :
    ∀ {d : ℕ}, (15 ≤ d ∧ d ≤ 19 ∨ d = 21 ∨ d = 22) → ∀ w : PointOfOrder d 61,
      ¬ IsOne ((toLocalModel X F R E).SS 61 15) ((toLocalModel X F R E).Z w) ∧
      ¬ IsOne ((toLocalModel X F R E).SS 61 20) ((toLocalModel X F R E).Z w) ∧
      ¬ IsOne (toLocalModel X F R E).O20_61 ((toLocalModel X F R E).Z w) := by
  intro d hd w
  have hp : (61 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 61 := by norm_num
  have hfin := diamondFinite_61_3 S
  have hle := RedModel.Zfull_deg_le hX hR w
  have hg := S.gon_bound 61 hp h5
  -- `⟨3⟩ = ⟨2⟩^6` fixes the supersingular points (`lem:frob2`)
  have hss : ∀ y : NR F 61, toKind (F.kind y.val) = Kind.supersingular →
      F.dia 3 y.val = y.val := by
    intro y hy
    have h2 := S.frob2 hp h5 y.val (Or.inl (kind_of_toKind_ss hy))
    have h64 := S.fdia.pow_fix hp h5 (by norm_num) h2 6
    rw [S.fdia.dia_mod hp h5] at h64
    exact h64
  -- the common step: `Z = {y}`, `⟨3⟩ y = y`, `deg y = k ∈ {15, 20}`, `d ≠ 15`
  have step : ∀ (y : NR F 61) (k : ℕ), F.dia 3 y.val = y.val → F.deg y.val = k →
      (k = 15 ∨ k = 20) → d ≠ 15 → R.Zfull w = {y.val} → False := by
    intro y k hy3 hyk hk hd15 hZ
    have hkd : F.divDeg (R.Zfull w) = k := by rw [hZ, divDeg_one, hyk]
    have hkle : k ≤ d := hkd ▸ hle
    have := stab_Z S hX hR hp h5 (by norm_num) hfin w (by rw [hZ]; simp [hy3]) hkd (by omega)
    rw [ord_61] at this
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    by_cases hd15 : d = 15
    · subst hd15; exact prop61_d15 S E hX hR w h
    · exact step y 15 (hss y hy.1) hy.2 (Or.inl rfl) hd15 hZ
  · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    have hkd : F.divDeg (R.Zfull w) = 20 := by rw [hZ, divDeg_one]; exact hy.2
    exact step y 20 (hss y hy.1) hy.2 (Or.inr rfl) (by omega) hZ
  · obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
    obtain ⟨hy3, hy20⟩ := SF.o20_61 _ hy
    have hkd : F.divDeg (R.Zfull w) = 20 := by rw [hZ, divDeg_one, hy20]
    exact step y 20 hy3 hy20 (Or.inr rfl) (by omega) hZ


end P43_61Sec

/-! ## `prop:41`

The proof of `prop:41` is the finiteness argument of `prop:cusps` (`J₁(41)(ℚ)` finite,
`lem:torsion` d), `lem:closed`) applied to `D` and `S + C`, where `S` is the trace of an explicit
point of degree `14` on `X₁(41)` (or an image under `Δ(41)`) with `S̄ = Z`. The explicit point is
the (F) + (M) input `Lift41`: every closed point `y` of `O₁₄` at `41` has degree `14` and is the
reduction of a non-cuspidal closed point `s` of `X₁(41)` (`degree15/lift41_charzero.m`,
`degree15/known41_lifting.m`).
-/

section P41Sec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (F) + (M) The explicit points behind `O₁₄` at `41` (`degree15/lift41_charzero.m`,
`degree15/known41_lifting.m`): each `y ∈ O₁₄` has degree `14` and is the reduction `s̄` of a
non-cuspidal closed point `s` of `X₁(41)` (the closed point of degree `14` of the trace of the
explicit point of degree `14`, or of one of its images under `Δ(41)`). -/
def Lift41 (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O14_41, F.deg y = 14 ∧ ∃ s : X.Cl 41, ¬ X.IsCusp s ∧ R.red s = {y}

/-- **The field `prop_41` of `LocalInputs2`** (`prop:41`): for `d ∈ {15, 16}`, `Z ≠ O₁₄`.

Proof (the paper's): if `Z = {y}`, `y ∈ O₁₄`, take `s` with `s̄ = y` (`Lift41`); then `D` and
`s + C` both reduce to `Z + C'`, `c = d - 14 ∈ {1, 2}`; `[D - s - C]` is torsion (`J₁(41)(ℚ)`
finite) with reduction `0`, so it is `0` (`lem:torsion` d)), and `D = s + C` (`lem:closed`,
`d ≤ 16 < 22 = gon`), which is impossible as `C ≠ 0` is cuspidal and `D` has no cusps. -/
theorem prop_41_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (L : Lift41 X F R E) :
    ∀ {d : ℕ}, (d = 15 ∨ d = 16) → ∀ w : PointOfOrder d 41,
      ¬ IsOne (toLocalModel X F R E).O14_41 ((toLocalModel X F R E).Z w) := by
  intro d hd w h
  have hp : (41 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 41 := by norm_num
  have hRC := S.ratCusp 41 hp h5
  have hRa := RedLink.toAt hR 41
  have hRP := S.redPic 41 hp h5
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
  obtain ⟨hy14, s, hs, hsred⟩ := L _ hy
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun z hz => (Multiset.mem_filter.mp hz).2)
  have hc : F.divDeg (R.Cprime w) = d - 14 := by
    have h1 := Cprime_deg hX hR w
    have h2 : F.divDeg (R.Zfull w) = 14 := by rw [hZ, divDeg_one, hy14]
    omega
  have hCdeg : X.divDeg C = d - 14 := by rw [← divDeg_bind_red hRa C, hCred, hc]
  have hsdeg : X.deg s = 14 := by rw [← hRa.red_deg s, hsred, divDeg_one, hy14]
  set D := X.trace w
  have hDdeg : X.divDeg D = d := hX.trace_deg w
  have hEdeg : X.divDeg (s ::ₘ C) = d := by
    rw [divDeg_cons, hsdeg, hCdeg]; omega
  set T := S.P.divCls D - S.P.divCls (s ::ₘ C)
  have hTJ : T ∈ S.P.J 41 := by
    change S.P.pdeg 41 T = 0
    rw [map_sub, S.pic.pdeg_divCls hp h5, S.pic.pdeg_divCls hp h5, hDdeg, hEdeg, sub_self]
  have htor := isOfFinAddOrder_of_J_finite S.P (S.J1_finite 41 (by simp)) hTJ
  have hred : S.RP.redP 41 T = 0 := by
    rw [map_sub, redP_divCls hRP, redP_divCls hRP, Multiset.cons_bind, hsred, hCred]
    change S.RP.divClsF (R.Dbar w) - _ = 0
    rw [R.Dbar_eq, hZ, Multiset.singleton_add, sub_self]
  have hT0 := hRP.red_inj T hTJ htor hred
  have heq := S.closed hp h5 D (s ::ₘ C) (hDdeg.trans hEdeg.symm) (sub_eq_zero.mp hT0)
    (by rw [hDdeg, S.gon_41]; omega)
  -- `C ≠ 0`
  have hcard : Multiset.card C = d - 14 := by
    rw [← hCdeg]
    unfold X1Model.divDeg
    rw [Multiset.map_congr rfl (fun c hc => hRC.rat_deg c (hCrat c hc))]
    simp
  obtain ⟨c, hcC⟩ : ∃ c, c ∈ C := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hcD : c ∈ D := by rw [heq]; exact Multiset.mem_cons_of_mem hcC
  exact hX.trace_not_cusp w c hcD (hRC.rat_cusp c (hCrat c hcC))


end P41Sec

section Local3Sec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

/-- The narrower inputs of the local method after track A2. Categories as in `LocalInputs2`:
(E) external theorem, (O) original theory of the paper, (M) model comparison, (F) finite
computational evidence. -/
structure LocalInputs3 : Type 1 where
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
  /-- (M) the diamond action at `53` -/
  equiv53 : HeckeEquiv F H 53 2 26
  /-- (M/F) the census of `X₁(53)_{𝔽₂}` in degree `≤ 21` -/
  census53 : Census53Link F rep53
  /-- (F) the non-principality records of the sieve at `53` -/
  records53 : Records53 F H rep53
  /-- the closed point of each census source at the ordinary-only levels -/
  repOrd : (L : OrdLevel) → ℕ → F.Pt L.p
  /-- (M/F) the censuses at the ordinary-only levels -/
  censusOrd : ∀ L ∈ OrdLevels.all, OrdCensusLink F L (repOrd L)
  /-- (F) the type records of the sieve at the ordinary-only levels -/
  recordsOrd : ∀ L ∈ OrdLevels.all, OrdRecords F H L (repOrd L)
  /-- the closed point of each census source at `73, 89, 109` -/
  repMix : (L : MixLevel) → ℕ → F.Pt L.p
  /-- (M/F, with (O) `lem:frob2`) the censuses at `73, 89, 109` -/
  censusMix : ∀ L ∈ MixLevels.all, MixCensusLink F H L (repMix L)
  /-- (F) the records of the sieve at `73, 89, 109` -/
  recordsMix : ∀ L ∈ MixLevels.all, MixRecords F H L (repMix L)
  /-- the closed point of each census source at `61` -/
  rep61 : ℕ → F.Pt 61
  /-- (M/F) the census at `61` -/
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
  /-- (M/F) the census at `41` -/
  census41 : Census41Link F H E rep41
  /-- (F) the records of the sieve at `41` -/
  records41 : Records41 F H rep41
  /-- the closed point of each census source at `43` -/
  rep43 : ℕ → F.Pt 43
  /-- (M/F) the census at `43` -/
  census43 : Census43Link F H E rep43
  /-- (F) the records of the sieve at `43` -/
  records43 : Records43 F H rep43
  /-- the closed point of each census source at `113` -/
  rep113 : ℕ → F.Pt 113
  /-- (M/F, O) the census at `113` -/
  census113 : Census113Link F H E rep113
  /-- (F) the records of the sieve at `113` -/
  records113 : Records113 F H rep113
  /-- the closed point of each census source at `37` -/
  rep37 : ℕ → F.Pt 37
  /-- (M/F) the census at `37` -/
  census37 : Census37Link F E rep37
  /-- (F) + (M) the records of the sieve at `37` -/
  records37 : Records37 F H rep37
  -- track A2
  /-- the inputs of the `lem:stab` arguments (models of track C over `X`, `F`, `R`; (E), (O),
  (M), see `StabInputs`) -/
  stab : StabInputs X F R
  /-- (F) the stabiliser facts for the exceptional ordinary points (see `StabFix`) -/
  fix : StabFix F E rep113
  -- Section 5, restricted
  /-- (O; uses (E) `lem:fi` and (F) `formal_immersion.json`, `degree20/check_fi.log`) the
  formal-immersion part of `prop:cusps`: `Z ≠ 0` for `p ∈ {37, 43, 61, 67}` and
  `(d, p) ∈ {(16, 97), (20, 97)}` (`PropCuspsFI`). The rest of `prop:cusps` (`p ∈ {41, 47, 59,
  71}`, `p = 101`, `p = 97` with `d ∉ {16, 20}`) is proved (`prop_cusps_of`). -/
  prop_cusps_fi : PropCuspsFI X F R E
  -- Section 6
  /-- (F) + (M) the explicit points behind `O₁₄` at `41` (`degree15/lift41_charzero.m`,
  `degree15/known41_lifting.m`): each `y ∈ O₁₄` has degree `14` and is the reduction of a
  non-cuspidal closed point of `X₁(41)` (`Lift41`). Replaces the field `prop_41` (`prop_41_of`). -/
  lift41 : Lift41 X F R E
  /-- (O; uses (F) `verify53_q3.py`, (E) Mazur) `prop:53`, as in `LocalInputs2`. -/
  prop_53 : ∀ {d : ℕ}, 9 ≤ d → d ≤ 21 → ∀ w : PointOfOrder d 53,
    (toLocalModel X F R E).Z w ≠ 0 ∧
      ¬ IsOne ((toLocalModel X F R E).SS 53 13) ((toLocalModel X F R E).Z w)
  /-- (O; `lem:Y73`, `lem:Y89`) the last step of the proof of `prop:nonordinary`, as in
  `LocalInputs2`. -/
  nonordinary_Y : ∀ {d p : ℕ}, (d = 9 ∧ p = 73 ∨ d = 18 ∧ p = 73 ∨ d = 22 ∧ p = 89) →
    ∀ w : PointOfOrder d p, (toLocalModel X F R E).HasOrdinary ((toLocalModel X F R E).Z w)
  -- Section 6, restricted
  /-- (E, O; [MSD], the `5`-adic argument of `prop:37`, track C's `single_orbit`; `lem:fi` b), (F)
  `audit11/decic37.m`, `audit11/decic37_jets.m`) the parts of `prop:37` not proved here
  (`Prop37Rest`): for `d = 9` the closed point of a witness is not fixed by `⟨4⟩` (a statement in
  characteristic `0`); for `d = 11`, `Z` is not in the second orbit of `O₁₀`. -/
  prop_37_rest : Prop37Rest X F R E
  /-- (O; `lem:fi` b), (F) `lift43_14.m`, `known43_cot.m`) the case of `prop:43` not proved by
  `lem:stab`: `d = 16`, `Z ∈ O₁₄` (`Prop43Rest`). -/
  prop_43_rest : Prop43Rest X F R E

namespace LocalInputs3

/-- **`LocalInputs2` from `LocalInputs3`**: the fields `nonordinary_stab`, `prop_97`, `prop_113`,
`no_generic_o8_ss7`, `prop_61` are proved, `prop_41` is proved from `lift41`, and `prop_cusps`,
`prop_37_Z`, `prop_43` are proved from their restricted versions (the splits are proved); the other
fields are copied. -/
def toLocalInputs2 (I : LocalInputs3) : Sieve.LocalInputs2 where
  X := I.X
  F := I.F
  R := I.R
  H := I.H
  E := I.E
  rep53 := I.rep53
  hX := I.hX
  hR := I.hR
  hecke := I.hecke
  equiv53 := I.equiv53
  census53 := I.census53
  records53 := I.records53
  repOrd := I.repOrd
  censusOrd := I.censusOrd
  recordsOrd := I.recordsOrd
  repMix := I.repMix
  censusMix := I.censusMix
  recordsMix := I.recordsMix
  rep61 := I.rep61
  census61 := I.census61
  records61 := I.records61
  rep97 := I.rep97
  census97 := I.census97
  records97 := I.records97
  rep41 := I.rep41
  census41 := I.census41
  records41 := I.records41
  rep43 := I.rep43
  census43 := I.census43
  records43 := I.records43
  prop_cusps := prop_cusps_of I.stab I.E I.hX I.hR I.prop_cusps_fi
  rep113 := I.rep113
  census113 := I.census113
  records113 := I.records113
  no_generic_o8_ss7 := no_generic_o8_ss7_of I.stab I.E I.census113 I.fix I.hX I.hR
  prop_37_Z := prop_37_Z_of I.stab I.E I.fix I.hX I.hR I.prop_37_rest
  rep37 := I.rep37
  census37 := I.census37
  records37 := I.records37
  prop_41 := prop_41_of I.stab I.E I.hX I.hR I.lift41
  prop_43 := prop_43_of I.stab I.E I.fix I.hX I.hR I.prop_43_rest
  prop_53 := I.prop_53
  prop_61 := prop_61_of I.stab I.E I.fix I.hX I.hR
  nonordinary_stab := nonordinary_stab_of I.stab I.E I.hX I.hR
  nonordinary_Y := I.nonordinary_Y
  prop_97 := prop_97_of I.stab I.E I.hX I.hR
  prop_113 := prop_113_of I.stab I.E I.fix I.hX I.hR

/-- The models of `toLocalInputs2` are those of `LocalInputs3`. -/
theorem toLocalInputs2_model (I : LocalInputs3) :
    I.toLocalInputs2.X = I.X ∧ I.toLocalInputs2.R = I.R ∧ I.toLocalInputs2.E = I.E :=
  ⟨rfl, rfl, rfl⟩

end LocalInputs3

/-- **The local exclusion from `LocalInputs3`**: no pair `(d, p)` of Table 4 occurs. -/
theorem local_exclusion3 (I : LocalInputs3) {d p : ℕ} (h : IsLocal d p) : p ∉ S d :=
  local_exclusion2 I.toLocalInputs2 h


end Local3Sec

end Paper57.Stage2.Stab
