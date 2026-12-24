import Paper57.Stage2.Global.RankZero
import Paper57.Stage2.Global.DS41
import Paper57.Stage2.Global.Characters
import Paper57.Stage2.Global.Finite
import Paper57.Stage2.Global.GenH

/-!
# Paper 57, Stage 2 (track C): `GlobalCoreBase`, narrower inputs for Section 4

`GlobalCoreBase` (extended by `GlobalCore2` in `Subcover.lean` with the inputs of
`prop:subcover`) replaces the abstract data `Snew`, `ImageOnXH`, `X0HasNoncuspidalRationalPoint`,
`DiamondFinite`, `A2KillsTors`, `FixedPt` of `Paper57.GlobalCore` by definitions in a model of the
curves `X₁(p)` (the shared `X1Model` with geometric points, quotients and divisor classes), and
`GlobalCoreBase.toGlobalCore` (and `GlobalCore2.toGlobalCore`) *proves* the fields

* `S_sub_Snew` (was (M)): from `X1Link` (the shared interface, `sec:trace`),
* `orbits` (was (O), `lem:orbits` b)): from `X1GeomLink` (`Geom.lean`),
* `single_orbit` (was (M)): from `X1GeomLink` and `X1QuotLink`,
* `image_deg_one` (was (M)): from `X1QuotLink`,
* `rankzero` (was (O), `prop:rankzero`, first sentence): from `X1PicLink`, `closed`, `dst22`,
  `J1_finite` and `lem_torsion_b` (`RankZero.lean`),
* `DS41` (was (E/M), `prop:DS41` = `[DSt, Proposition 4.1]`): from `X1PicLink`, `picComm`,
  `X1GeomLink`, `closed`, `dst22` (`DS41.lean`),
* `DS75` (was (E/O), `prop:DS75`): for `d ≤ 79` from `prop:DS41` (proved), `lem_finite_gen`
  and `gH_eq` (`H = ⟨r^{str}⟩`, `GenH.lean`), `gon_bound` and `X1QuotLink.piH_orbit`; for `d ≥ 80` the
  field `DS75_large` (`GlobalCoreBase.DS75`),
* `lem_finite` (was (E)): from the general form `lem_finite_gen` (E) and `picDia` (M),
* `subcover` (was (O), `prop:subcover`): from `SubcoverInputs` (`Subcover.lean`, in
  `GlobalCore2.toGlobalCore`).

The remaining fields of `GlobalCore` are kept with the same mathematical content, restated on the
model where they mention the replaced data (`mazur`, `lem_torsion_b`), or
verbatim (`gon`, `gon_bound`, `gon_47`). The datum `str` is defined from mathlib's Dirichlet
characters and an abstract predicate `IsStrange`; `str_two_dvd` is proved (`Characters.lean`), and
`str_eq` is proved from `strange_orders` (the orders of the strange characters in `[DSt, Table 2]`).
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2

/-- Narrower inputs for Section 4 (apart from `prop:large` and `prop:subcover`, whose inputs are
`SubcoverInputs`, `Subcover.lean`). Category tags as in
`Paper57.GlobalCore`: (E) external theorem, (O) original theory of this paper, (M) model
comparison, (F) finite evidence. -/
structure GlobalCoreBase : Type 1 where
  /-- Abstract data: the closed points of the curves `X₁(p)` (shared interface). -/
  X : X1Model
  /-- (M) `sec:trace`: the closed point of a witness is non-cuspidal of degree dividing `d`. -/
  link : X1Link X
  /-- Abstract data: geometric points, Galois and diamond actions, the data of `lem:CM`. -/
  G : X1Geom X
  /-- (M, E) Closed points are Galois orbits; the diamond action; `lem:CM` from Silverberg (E)
  and the automorphism step (M). See `X1GeomLink`. -/
  geom : X1GeomLink G
  /-- Abstract data: `X₀(p)`, `X_H` (`#H = (p-1)/(2 str(p))`) and the quotient maps. -/
  Q : X1Quot G
  /-- (M) The quotient maps are morphisms over `ℚ`, `X₁(p) → X₀(p)` is `Δ(p)`-invariant. -/
  quot : X1QuotLink Q
  /-- Abstract data: divisor classes over `ℚ`, `T₂`, `⟨a⟩`, a rational cusp. -/
  P : X1Pic X
  /-- (M, and (E) for `T₂ c₀`) See `X1PicLink`. -/
  pic : X1PicLink P
  /-- Abstract data: `IsStrange p χ` means that the Dirichlet character `χ` modulo `p` (mathlib's
  `DirichletCharacter ℂ p`) is strange (`[DSt, Definition 5.1]`: `χ` is non-trivial and even, and
  some newform of weight `2`, level `p` and character `χ` has `L(f, 1) = 0`). Then
  `str(p) = strOf p (IsStrange p)` is the order of the group they generate. Only evenness is
  imposed (`strange_even`); non-triviality is not needed. It stands for the actual predicate of
  `[DSt, Definition 5.1]` at every prime; `strange_orders` pins it down only for `p < 10^5`
  (review 2026-12-23, S4). -/
  IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop
  /-- (M, definition) strange characters are even. -/
  strange_even : ∀ p (χ : DirichletCharacter ℂ p), IsStrange p χ → χ.Even
  /-- (E/F) `[DSt, Proposition 5.2 and Table 2]` (transcribed in `strangeRaw`): for `p < 10^5`,
  the orders of the strange characters modulo `p` are exactly the orders listed for `p` in
  Table 2 (none if `p` is not listed). (Stage 1 assumed the consequence `str(p) = strTable p`,
  now `GlobalCoreBase.str_eq`.) -/
  strange_orders : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
    (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
      n ∈ (strangeRaw.lookup p).getD []
  /-- (M, definition of `X_H`) `X_H = X₁(p)/H` for the subgroup `H = ⟨r^{str(p)}⟩` of `Δ(p)`,
  `r` a primitive root (`gHdef`): the unique subgroup of order `(p-1)/(2 str(p))`, on which all the
  strange characters are trivial (`gH_ord`, `gH_ker` are proved). -/
  gH_eq : ∀ p, p.Prime → 5 ≤ p → Q.gH p = gHdef p (IsStrange p)
  /-- (E/O) `prop:DS75` (`[DSt, Corollary 7.5 and its proof]` with `κ = 720`) for `d ≥ 80` only,
  stated for every non-cuspidal closed point `x` of degree `d` (c) is about the image of `x` on
  `X_H`). For `d ≤ 79` it is *proved* (`GlobalCoreBase.DS75`) from `prop:DS41` (proved),
  `lem_finite_gen`, `gon_bound` and `lem:orbits` b) (proved); the main theorem only uses
  `d ≤ 22`. -/
  DS75_large : ∀ d p, 80 ≤ d → p.Prime → 5 ≤ p → ∀ x : X.Cl p, ¬ X.IsCusp x → X.deg x = d →
    p ^ 2 ≤ 720 * d + 1 ∨ (Even d ∧ (p = 2 * d + 1 ∨ p = 3 * d + 1)) ∨
      ((p - 1) / (2 * strOf p (IsStrange p)) ∣ d ∧
        (Q.XH p).deg (Q.piH p x) = d / ((p - 1) / (2 * strOf p (IsStrange p))))
  /-- (E) Mazur `[mazur78, Theorem 1]` on the model's `X₀(p)`. -/
  mazur : ∀ p, p.Prime → X0Rat Q p → p ∈ mazurPrimes
  /-- Abstract data: `gon p = gon_ℚ X₁(p)`. -/
  gon : ℕ → ℕ
  /-- (E) as `GlobalCore.gon_bound`. -/
  gon_bound : ∀ p, p.Prime → 5 ≤ p → p ^ 2 - 1 ≤ 120 * gon p
  /-- (E) as `GlobalCore.gon_47`. -/
  gon_47 : gon 47 = 29
  /-- (M) `⟨1⟩ = 1` and `⟨ab⟩ = ⟨a⟩⟨b⟩` on `Pic p`. -/
  picDia : X1PicDia P
  /-- (E) `lem:finite` for `H` trivial (Kato), in its general form: `α J₁(p)(ℚ)` is finite for
  every `α ∈ ℤ[Δ(p)]` with `χ(α) = 0` for the trivial and the strange characters. Stage 1's
  `lem_finite`, the instance `lem_finite_H` used for `DS75`, and the instance for
  `α = (σ-1)(1+u)` used for `prop:subcover` are derived from it. -/
  lem_finite_gen : LemFiniteGen P IsStrange
  /-- (E) `lem:torsion` b) for `H` trivial on the model: `A₂` kills `J₁(p)(ℚ)_tors`. -/
  lem_torsion_b : ∀ p, p.Prime → 5 ≤ p → P.A2KillsTors p
  /-- (M) `T₂` commutes with the diamond operators on `Pic p` (used to prove `prop:DS41`). -/
  picComm : X1PicComm P
  /-- (E) `lem:finite`, last sentence (`[DKSS, Proposition 3.1]`): `J₁(p)(ℚ)` is finite for
  `p ∈ {41, 47, 59, 71}`. -/
  J1_finite : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (P.J p).Finite
  /-- (O; the paper's elementary `lem:closed`) `lem:closed` for `X₁(p)` over `ℚ`, with `gon`: linearly equivalent effective divisors
  over `ℚ` of the same degree `e < gon_ℚ X₁(p)` are equal (a non-constant function with divisor
  `D₁ - D₂` would have degree `≤ e`). -/
  closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
    X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂
  /-- (E) `[DSt, Proposition 2.2]` for `A₂`, see `DSt22`. -/
  dst22 : DSt22 P

namespace GlobalCoreBase

/-- `str(p)`: the order of the group generated by the strange characters modulo `p`. -/
noncomputable def str (I : GlobalCoreBase) (p : ℕ) : ℕ := strOf p (I.IsStrange p)

/-- `2 str(p) ∣ p - 1` (was the (M) field `GlobalCore.str_two_dvd`). -/
theorem str_two_dvd (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * I.str p ∣ p - 1 :=
  have : Fact p.Prime := ⟨hp⟩
  two_strOf_dvd (by omega) _ (I.strange_even p)

/-- `str(p) = strTable p` for `p < 10^5` (Stage 1's field `str_eq`): the group generated by
the strange characters is cyclic of order the lcm of their orders. -/
theorem str_eq (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (hlt : p < 10 ^ 5) :
    strOf p (I.IsStrange p) = strTable p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [strOf_eq_foldr_lcm _ _ (I.strange_orders p hp hlt)]
  unfold strTable
  cases strangeRaw.lookup p <;> rfl

/-- Stage 1's `lem_finite`: `(⟨a⟩ - 1) J₁(p)(ℚ)` is finite if `p` is not strange. -/
theorem lem_finite (I : GlobalCoreBase) (p a : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a)
    (hs : I.str p = 1) : I.P.DiamondFinite p a :=
  have : Fact p.Prime := ⟨hp⟩
  diamondFinite_of_gen I.picDia I.lem_finite_gen hp h5 ha (fun χ hχ => by
    rw [eq_one_of_strOf_eq_one hs hχ]
    have hu : ((a : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hu))

/-- `gH p` is prime to `p`. -/
theorem gH_ndvd (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ I.Q.gH p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [I.gH_eq p hp h5]; exact gHdef_ndvd _

/-- `#H = ord(gH) = (p-1)/(2 str(p))`. -/
theorem gH_ord (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ordDelta p (I.Q.gH p) = (p - 1) / (2 * strOf p (I.IsStrange p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [I.gH_eq p hp h5]; exact gHdef_ord (by omega) _ (I.strange_even p)

/-- The strange characters are trivial at `gH p`. -/
theorem gH_ker (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (χ : DirichletCharacter ℂ p) (hχ : I.IsStrange p χ) : χ (I.Q.gH p : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [I.gH_eq p hp h5]; exact gHdef_ker _ hχ

/-- `(⟨gH⟩ - 1) J₁(p)(ℚ)` is finite (the strange characters are trivial on `H`). -/
theorem lem_finite_H (I : GlobalCoreBase) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    I.P.DiamondFinite p (I.Q.gH p) :=
  diamondFinite_of_gen I.picDia I.lem_finite_gen hp h5 (I.gH_ndvd p hp h5) (I.gH_ker p hp h5)

theorem ds41n_le (p a : ℕ) : ds41n p a 2 ≤ 6 := by
  unfold ds41n; split_ifs <;> norm_num

/-- `prop:DS75` (`[DSt, Corollary 7.5]` with `κ = 720`), for every non-cuspidal closed point `x`
of degree `d ≥ 1` of `X₁(p)`. For `d ≤ 79` it is proved: if `p² > 720 d + 1`, then `3d < p - 1`
and `6d < gon`, so `x` is fixed by `H = ⟨gH⟩` (`prop:DS41`, proved), `H` acts freely on its
geometric points (`lem:CM`), and the image of `x` on `X_H` has degree `d/#H`
(`deg_piH_mul`). For `d ≥ 80` it is the field `DS75_large`. -/
theorem DS75 (I : GlobalCoreBase) (d p : ℕ) (hd : 1 ≤ d) (hp : p.Prime) (h5 : 5 ≤ p)
    (x : I.X.Cl p) (hnc : ¬ I.X.IsCusp x) (hdeg : I.X.deg x = d) :
    p ^ 2 ≤ 720 * d + 1 ∨ (Even d ∧ (p = 2 * d + 1 ∨ p = 3 * d + 1)) ∨
      ((p - 1) / (2 * strOf p (I.IsStrange p)) ∣ d ∧
        (I.Q.XH p).deg (I.Q.piH p x) = d / ((p - 1) / (2 * strOf p (I.IsStrange p)))) := by
  by_cases h80 : 80 ≤ d
  · exact I.DS75_large d p h80 hp h5 x hnc hdeg
  by_cases ha : p ^ 2 ≤ 720 * d + 1
  · exact Or.inl ha
  right; right
  push Not at ha h80
  have h3 : 3 * d < p - 1 := by
    by_contra h
    have hp3 : p ≤ 3 * d + 1 := by omega
    have : p ^ 2 ≤ (3 * d + 1) ^ 2 := Nat.pow_le_pow_left hp3 2
    nlinarith
  have hgon : ds41n p (I.Q.gH p) 2 * d < I.gon p := by
    have h1 := I.gon_bound p hp h5
    have h2 := ds41n_le p (I.Q.gH p)
    have : ds41n p (I.Q.gH p) 2 * d ≤ 6 * d := Nat.mul_le_mul_right _ h2
    omega
  have hgH := I.gH_ndvd p hp h5
  have hfix := ds41 I.geom I.pic I.picComm I.closed I.dst22 hp h5 hgH (I.lem_finite_H p hp h5)
    (I.lem_torsion_b p hp h5) hgon x hnc hdeg
  have hmul := deg_piH_mul I.geom I.quot hp h5 hgH hnc hfix (by rw [hdeg]; exact h3)
  rw [I.gH_ord p hp h5, hdeg] at hmul
  have hpos : 0 < (p - 1) / (2 * strOf p (I.IsStrange p)) := by
    rw [← I.gH_ord p hp h5]; exact (ordDelta_spec hp hgH).1
  refine ⟨⟨_, by rw [← hmul, mul_comm]⟩, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- The first sentence of `prop:rankzero` at all four primes `41, 47, 59, 71`. -/
theorem rankzero (I : GlobalCoreBase) :
    ∀ p ∈ ([41, 47, 59, 71] : List ℕ), ∀ d, 3 * d < I.gon p → p ∉ S d := by
  intro p hp d hgon
  have hpr : p.Prime ∧ 5 ≤ p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  exact not_mem_S_of_J_finite I.link I.pic I.closed I.dst22 hpr.1 hpr.2 (I.J1_finite p hp)
    (I.lem_torsion_b p hpr.1 hpr.2) hgon

/-- `GlobalCore` from the narrower inputs and `prop:subcover` (given separately: it is proved from
`SubcoverInputs` in `Subcover.lean`, see `GlobalCore2.toGlobalCore`): the fields `S_sub_Snew`,
`str_eq`, `str_two_dvd`, `DS75` (for `d ≤ 79`; `d ≥ 80` is `DS75_large`), `image_deg_one`, `DS41`,
`orbits`, `single_orbit` and `rankzero` are proved. -/
noncomputable def toGlobalCore (I : GlobalCoreBase)
    (hsub : 97 ∉ S 12 ∧ 101 ∉ S 10 ∧ 193 ∉ S 16) : GlobalCore where
  Snew := Snew I.X
  S_sub_Snew := fun _ _ _ _ _ h => S_sub_Snew I.link h
  str := I.str
  str_eq := I.str_eq
  str_two_dvd := I.str_two_dvd
  ImageOnXH := ImageOnXH I.Q
  DS75 := by
    rintro d p hd hp h5 ⟨x, hnc, hdeg⟩
    rcases GlobalCoreBase.DS75 I d p hd hp h5 x hnc hdeg with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, x, hnc, hdeg, h2⟩)
  X0HasNoncuspidalRationalPoint := X0Rat I.Q
  image_deg_one := fun _ _ hp h5 h => image_deg_one I.quot hp h5 h
  mazur := I.mazur
  gon := I.gon
  gon_bound := I.gon_bound
  gon_47 := I.gon_47
  DiamondFinite := I.P.DiamondFinite
  lem_finite := I.lem_finite
  A2KillsTors := I.P.A2KillsTors
  lem_torsion_b := I.lem_torsion_b
  FixedPt := FixedPt I.X
  DS41 := by
    rintro p a d hp h5 ha _ hfin hA2 hgon ⟨x, hnc, hdeg⟩
    exact ⟨x, hnc, hdeg, ds41 I.geom I.pic I.picComm I.closed I.dst22 hp h5 ha hfin hA2 hgon x hnc
      hdeg⟩
  orbits := fun _ _ _ hp h5 ha _ hfix h3 => orbits I.geom hp h5 ha hfix h3
  single_orbit := fun _ _ _ hp h5 ha _ hfix h3 hord =>
    single_orbit I.geom I.quot hp h5 ha hfix h3 hord
  rankzero := fun p hp d _ hgon => I.rankzero p (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto) d hgon
  subcover := hsub

end GlobalCoreBase

end Paper57.Stage2.Global
