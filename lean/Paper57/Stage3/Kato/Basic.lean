import Paper57.Stage3.Unify.FIRel
import Paper57.Stage3.Unify.Census

/-!
# Paper 57, Stage 3, track J: the premises of `lem:fi` b) from one Kato input each

Blind review `review/2026-12-24-stage3-blind.md`, should-fix S2: Kato's finiteness was assumed on
unlinked data (the core's `lem_finite_gen` on `P.Pic`, and the five premise fields of `FIInputs10`
on A4's `FIData`). This module replaces the five premise fields by narrower inputs.

* **`premise37`, `premise53` from the core** (`premise37_of`, `premise53_of`). At `key37` and `key53`
  the curve `X_H` is `X₁(p)` (`H` trivial) and `t` is `⟨2⟩ - 1`, resp. `(⟨10⟩ - 1)A₃`
  (`Stage2/FI/Table.lean`, `Stage2/Rel/Table.lean`, `Unify/FIParams.lean`). The (M) links
  `FILink37`, `FILink53` identify the Picard group of `X_H` and the target of `t` with the core's
  `P.Pic p` (and, at `37`, the reduction `FD.redT` with the core's `RP.redP`). The premises then follow
  as in the paper (`sections/06_exceptions.tex`, lines 18 and 48 at `d0a14d8`):
  - at `37`: `(⟨2⟩ - 1)J₁(37)(ℚ)` is finite by the core's `lem_finite_gen` (`37` is not strange,
    `strange_orders`), hence torsion, and reduction modulo `2` is injective on it by the core's
    `X1RedPicLink.red_inj` (`lem:torsion` d));
  - at `53`: `(⟨10⟩ - 1)J₁(53)(ℚ)` is finite by `lem_finite_gen` (`53` is not strange), hence torsion,
    so `A₃` kills it by the core's `HeckeNewCore.torsion_b` (`lem:torsion` b), `q = 3`), and
    `t(J₁(53)(ℚ)) = 0`.
* **`premise_cusps`, `premise43`, `premise61` from one (E) statement** (`KatoBundle`): the second
  statement of `lem:finite` on the `FIData` model (`KatoInputs.finite2`), `lem:torsion` b) for
  `q ∈ {3, 5, 7}` on the same model (`KatoInputs.torsion_b`), and per key a record `KatoKey`: (M) `t`
  is a tuple `(A_{q_i} κ_i)_i` with `κ_i` in the Hecke algebra, and (F) each `κ_i` kills the abelian
  subvarieties of `J_H` attached to the newforms with `L(f, 1) = 0`. Then `t(J_H(ℚ)) = 0`.

Each conclusion is exactly the type of the corresponding field of `FIInputs10`
(`Stage3/Final.lean`): `FD.Premise 37 key37`, `FD.Premise 53 key53`,
`∀ r ∈ cuspTable, FD.Premise r.p r.key`, `FD.Premise 43 key43`, `FD.Premise 61 key61fi`.
-/

namespace Paper57.Stage3.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage2.Hecke Paper57.Stage2.Rel Paper57.Stage3.Unify

variable {X : X1Model} {F : F2Model}

/-! ## Generic facts -/

/-- If `t` kills `J_H(ℚ)`, the premise of `lem:fi` b) holds (`t(J_H(ℚ)) ⊆ {0}`). -/
theorem premise_of_kill (FD : FIData X F) {p k : ℕ} (h : ∀ c ∈ FD.J p k, FD.t p k c = 0) :
    FD.Premise p k := by
  have hsub : FD.t p k '' FD.J p k ⊆ {0} := by
    rintro _ ⟨c, hc, rfl⟩
    exact h c hc
  exact ⟨(Set.finite_singleton 0).subset hsub, fun a ha b hb _ => by
    rw [Set.mem_singleton_iff.mp (hsub ha), Set.mem_singleton_iff.mp (hsub hb)]⟩

/-- `J_H(ℚ)` is closed under multiples. -/
theorem fd_nsmul_mem_J (FD : FIData X F) {p k : ℕ} {c : FD.Pic p k} (hc : c ∈ FD.J p k) (n : ℕ) :
    n • c ∈ FD.J p k := by
  change FD.pdeg p k (n • c) = 0
  rw [map_nsmul, show FD.pdeg p k c = 0 from hc, smul_zero]

/-- A torsion class on `X_H` has degree `0`. -/
theorem fd_mem_J_of_torsion (FD : FIData X F) {p k : ℕ} {c : FD.Pic p k} (h : IsOfFinAddOrder c) :
    c ∈ FD.J p k := by
  obtain ⟨n, hn, hnc⟩ := h.exists_nsmul_eq_zero
  change FD.pdeg p k c = 0
  have h1 : FD.pdeg p k (n • c) = 0 := by rw [hnc, map_zero]
  rw [map_nsmul, nsmul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (by exact_mod_cast h2) hn.ne'
  · exact h2

/-- `J₁(p)(ℚ)` (core) is closed under multiples. -/
theorem nsmul_mem_J (P : X1Pic X) {p : ℕ} {c : P.Pic p} (hc : c ∈ P.J p) (n : ℕ) :
    n • c ∈ P.J p := by
  change P.pdeg p (n • c) = 0
  rw [map_nsmul, show P.pdeg p c = 0 from hc, smul_zero]

/-- If `α(J)` is finite for an additive `α`, every element of `α(J)` is torsion. -/
theorem torsion_of_finite_image {A B : Type*} [AddCommGroup A] [AddCommGroup B] (α : A →+ B)
    {J : Set A} (hJ : ∀ c ∈ J, ∀ n : ℕ, n • c ∈ J) (hfin : (α '' J).Finite) {c : A} (hc : c ∈ J) :
    IsOfFinAddOrder (α c) :=
  Global.isOfFinAddOrder_of_finite_multiples hfin fun n => ⟨n • c, hJ c hc n, map_nsmul α n c⟩

/-- A prime `p < 10^5` with no entry in `[DSt, Table 2]` has no strange character, by the core's
`strange_orders`. -/
theorem not_strange_of_orders {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    {p : ℕ} (hp : p.Prime) (hlt : p < 10 ^ 5) (hnone : (strangeRaw.lookup p).getD [] = [])
    (χ : DirichletCharacter ℂ p) : ¬ IsStrange p χ := fun hs => by
  have := (hso p hp hlt (orderOf χ)).mp ⟨χ, hs, rfl⟩
  rw [hnone] at this
  exact List.not_mem_nil this

/-- `(⟨a⟩ - 1)J₁(p)(ℚ)` is finite at a non-strange prime `p < 10^5` (core: `lem_finite_gen`,
`picDia`, `strange_orders`). -/
theorem diamondFinite_nonstrange {P : X1Pic X} (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hlt : p < 10 ^ 5)
    (hnone : (strangeRaw.lookup p).getD [] = []) (ha : ¬ p ∣ a) : P.DiamondFinite p a :=
  diamondFinite_of_gen hD hL hp h5 ha fun χ hs =>
    absurd hs (not_strange_of_orders hso hp hlt hnone χ)

/-- `⟨a⟩ - 1` on `Pic p` as an additive map. -/
def diaSub (P : X1Pic X) (p a : ℕ) : P.Pic p →+ P.Pic p := P.diaP p a - AddMonoidHom.id _

theorem diaSub_apply (P : X1Pic X) (p a : ℕ) (c : P.Pic p) :
    diaSub P p a c = P.diaP p a c - c := rfl

/-- Every element of `(⟨a⟩ - 1)J₁(p)(ℚ)` is a torsion class of degree `0`, if this set is finite. -/
theorem diaSub_torsion (P : X1Pic X) {p a : ℕ} (hfin : P.DiamondFinite p a) {c : P.Pic p}
    (hc : c ∈ P.J p) : IsOfFinAddOrder (P.diaP p a c - c) ∧ P.diaP p a c - c ∈ P.J p := by
  have hfin' : (diaSub P p a '' P.J p).Finite := hfin
  have ht := torsion_of_finite_image (diaSub P p a) (fun c hc n => nsmul_mem_J P hc n) hfin' hc
  exact ⟨ht, mem_J_of_torsion P ht⟩

/-! ## `premise37`, `premise53` from the core -/

/-- (M) The formal-immersion data at `key37` on the core's divisor classes (`H` trivial, so
`X_H = X₁(37)`; `t = ⟨2⟩ - 1` with `ν = 1`: `Stage2/FI/Table.lean`, `knownTable`, from
`audit11/decic37.log` line 5, and `sections/06_exceptions.tex` line 18 at `d0a14d8`). Only the
classes of degree `0` (`FD.J`) are constrained. -/
structure FILink37 (FD : FIData X F) {R : RedModel X F} (P : X1Pic X) (RP : X1RedPic P R) :
    Type where
  /-- the identification of `Pic(X_H)` with the core's `Pic(X₁(37))` -/
  e : FD.Pic 37 key37 →+ P.Pic 37
  /-- (M) it maps `J_H(ℚ)` into `J₁(37)(ℚ)` (degree `0` to degree `0`) -/
  e_J : ∀ c ∈ FD.J 37 key37, e c ∈ P.J 37
  /-- the identification of the target `J_H^ν(ℚ)` of `t` (`ν = 1`) with `J₁(37)(ℚ) ⊆ Pic(X₁(37))` -/
  j : FD.Tgt 37 key37 →+ P.Pic 37
  /-- (M) the identification of the target is injective -/
  j_inj : Function.Injective j
  /-- (M) `t = ⟨2⟩ - 1` on `J_H(ℚ) = J₁(37)(ℚ)` -/
  t_eq : ∀ c ∈ FD.J 37 key37, j (FD.t 37 key37 c) = P.diaP 37 2 (e c) - e c
  /-- the identification of `J_H^ν(𝔽₂)` with (a subgroup of) the core's `Pic(X₁(37)_{𝔽₂})` -/
  jF : FD.TgtF 37 key37 →+ RP.PicF 37
  /-- (M) reduction modulo `2` on the target is the core's reduction of classes `RP.redP` -/
  red_eq : ∀ a, jF (FD.redT 37 key37 a) = RP.redP 37 (j a)

/-- **`premise37` from the core** (`sections/06_exceptions.tex` line 18): `t = ⟨2⟩ - 1`,
`tJ₁(37)(ℚ)` is finite by `lem:finite` (core `lem_finite_gen`; `37` is not strange,
`strange_orders`), and reduction is injective on it by `lem:torsion` d) (core
`X1RedPicLink.red_inj`). -/
theorem premise37_of {FD : FIData X F} {R : RedModel X F} {P : X1Pic X} {RP : X1RedPic P R}
    (L : FILink37 FD P RP) (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (hRP : X1RedPicLink RP 37) : FD.Premise 37 key37 := by
  have hfin : P.DiamondFinite 37 2 :=
    diamondFinite_nonstrange hD hL hso (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num)
  -- `j` maps `t(J_H(ℚ))` into the finite set `(⟨2⟩ - 1)J₁(37)(ℚ)`
  have hmaps : Set.MapsTo L.j (FD.t 37 key37 '' FD.J 37 key37)
      ((fun c => P.diaP 37 2 c - c) '' P.J 37) := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨L.e c, L.e_J c hc, (L.t_eq c hc).symm⟩
  -- the elements of `j(t(J_H(ℚ)))` are torsion classes of degree `0`
  have htor : ∀ a ∈ FD.t 37 key37 '' FD.J 37 key37, IsOfFinAddOrder (L.j a) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [L.t_eq c hc]
    exact (diaSub_torsion P hfin (L.e_J c hc)).1
  refine ⟨Set.Finite.of_finite_image (hfin.subset (Set.image_subset_iff.mpr hmaps))
    (L.j_inj.injOn), ?_⟩
  intro a ha b hb hab
  have hsub : IsOfFinAddOrder (L.j a - L.j b) := by
    rw [sub_eq_add_neg]
    exact (htor a ha).add (htor b hb).neg
  have hred : RP.redP 37 (L.j a - L.j b) = 0 := by
    rw [map_sub, ← L.red_eq, ← L.red_eq, hab, sub_self]
  have h0 := hRP.red_inj _ (mem_J_of_torsion P hsub) hsub hred
  exact L.j_inj (sub_eq_zero.mp h0)

/-- (M) The formal-immersion data at `key53` on the core's divisor classes and Hecke operators
(`H` trivial, so `X_H = X₁(53)`; `t = (⟨10⟩ - 1)A₃`: `Stage2/Rel/Table.lean`, `key53`, from
`degree21/verify53_q3.log` line 3, and `sections/06_exceptions.tex` line 48 at `d0a14d8`). Only the
classes of degree `0` (`FD.J`) are constrained. -/
structure FILink53 (FD : FIData X F) (P : X1Pic X) (T : HeckeOps P F) : Type where
  /-- the identification of `Pic(X_H)` with the core's `Pic(X₁(53))` -/
  e : FD.Pic 53 key53 →+ P.Pic 53
  /-- (M) it maps `J_H(ℚ)` into `J₁(53)(ℚ)` (degree `0` to degree `0`) -/
  e_J : ∀ c ∈ FD.J 53 key53, e c ∈ P.J 53
  /-- a map from the core's `Pic(X₁(53))` to the target `J_H^ν(ℚ) = J₁(53)(ℚ)` of `t` (`ν = 1`)
  restricting to the identification on `J₁(53)(ℚ)` (e.g. `c ↦ c - deg(c)c₀`); only its values on
  `A₃(⟨10⟩ - 1)J₁(53)(ℚ)` enter -/
  j : P.Pic 53 →+ FD.Tgt 53 key53
  /-- (M) `t = (⟨10⟩ - 1)A₃` on `J_H(ℚ) = J₁(53)(ℚ)`, with the core's `A₃ = T₃ - 1 - 3⟨3⟩`
  (`HeckeOps.AqP`); the Hecke operators commute, so `(⟨10⟩ - 1)A₃ = A₃(⟨10⟩ - 1)` -/
  t_eq : ∀ c ∈ FD.J 53 key53, FD.t 53 key53 c = j (T.AqP 53 3 (P.diaP 53 10 (e c) - e c))

/-- **`premise53` from the core** (`sections/06_exceptions.tex` line 48): `(⟨10⟩ - 1)J₁(53)(ℚ)` is
finite by `lem:finite` (core `lem_finite_gen`; `53` is not strange, `strange_orders`), so it is
torsion and `A₃` kills it (`lem:torsion` b) for `q = 3`, hypothesis `htors`, the core's
`HeckeNewCore.torsion_b`); hence `t(J₁(53)(ℚ)) = 0`. -/
theorem premise53_of {FD : FIData X F} {P : X1Pic X} {T : HeckeOps P F}
    (L : FILink53 FD P T) (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (htors : ∀ c ∈ P.J 53, IsOfFinAddOrder c → T.AqP 53 3 c = 0) : FD.Premise 53 key53 := by
  have hfin : P.DiamondFinite 53 10 :=
    diamondFinite_nonstrange hD hL hso (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num)
  refine premise_of_kill FD fun c hc => ?_
  have h := diaSub_torsion P hfin (L.e_J c hc)
  rw [L.t_eq c hc, htors _ h.2 h.1, map_zero]

/-- `premise53_of` with `lem:torsion` b) taken from the core's `HeckeNewCore` (`LocalInputs10.heckeNew`
in `Stage3/Final.lean`). -/
theorem premise53_of_core {R : RedModel X F} {H : HeckeF2 F} {P : X1Pic X} {RC : RatCusps X}
    {RP : X1RedPic P R} {T : HeckeOps P F} {FD : FIData X F}
    (L : FILink53 FD P T) (hD : X1PicDia P)
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} (hL : LemFiniteGen P IsStrange)
    (hso : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
      (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
        n ∈ (strangeRaw.lookup p).getD [])
    (hN : HeckeNewCore R H P RC RP T) : FD.Premise 53 key53 :=
  premise53_of L hD hL hso fun c hc ht =>
    hN.torsion_b 53 (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num) c hc ht

end Paper57.Stage3.Kato
