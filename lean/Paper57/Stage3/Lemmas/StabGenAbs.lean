import Mathlib

/-!
# Paper 57, Stage 3, track B: `lem:stabgen` for an abstract curve, finite group and prime `ℓ`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/02_notation.tex`, `lem:stabgen`:

> Let `X` be a curve over `ℚ` with good reduction at a prime `ℓ`, `G` a finite group of
> automorphisms of `X` over `ℚ`, `α = ∑_{i ≤ k} g_i - ∑_{i ≤ k} g'_i ∈ ℤ[G]` with `α J(ℚ)` finite,
> and `D`, `C` effective divisors over `ℚ` of degrees `e`, `c`, such that `α` kills the class of the
> reduction of `D - C`. If `ℓ` is odd, or reduction modulo `2` is injective on `J(ℚ)_tors`, and
> `k(e + c) < gon_ℚ X`, then `∑ g_i D + ∑ g'_i C = ∑ g'_i D + ∑ g_i C`.

Stage 2 proved this for `X = X₁(p)`, `G = Δ(p)`, `ℓ = 2` on its `X1Model`
(`Paper57.Stage2.Stab.stabgen`). This module proves it for an abstract curve (`DivCurve`: closed
points over `ℚ`, divisor classes over `ℚ`), an abstract reduction modulo `ℓ` (`DivRed`: closed
points and divisor classes of the special fibre), and an abstract finite group `G` acting on both
(`DivAction`), so that it can be applied to quotients such as `Y = X₁(73)/⟨2⟩` with `ℓ = 3`
(`lem:Y73`). The prime `ℓ` enters only through the hypothesis `red_inj` (injectivity of reduction
on `J(ℚ)_tors`), which is `lem:torsion` a) for odd `ℓ` (E) and an assumption for `ℓ = 2`; the
gonality enters only through `closed` (`lem:closed` with `gon`).

Nothing here is an input: every result is proved from the hypotheses stated in it.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage3.Lemmas

/-- A curve over `ℚ` through its closed points (effective divisors are multisets of them) and its
divisor classes over `ℚ`. -/
structure DivCurve : Type 1 where
  /-- closed points -/
  Cl : Type
  /-- `[ℚ(x) : ℚ]` -/
  deg : Cl → ℕ
  /-- divisor classes over `ℚ` -/
  Pic : Type
  [grp : AddCommGroup Pic]
  /-- the class of a closed point -/
  cls : Cl → Pic
  /-- the degree of a class -/
  pdeg : Pic →+ ℤ

attribute [instance] DivCurve.grp

namespace DivCurve

variable (C : DivCurve)

/-- The degree of an effective divisor. -/
def divDeg (D : Multiset C.Cl) : ℕ := (D.map C.deg).sum

/-- The class of an effective divisor. -/
def divCls (D : Multiset C.Cl) : C.Pic := (D.map C.cls).sum

/-- `J(ℚ)`: the classes of degree `0`. -/
def J : Set C.Pic := {c | C.pdeg c = 0}

/-- (M) The degree of the class of a closed point is its degree. -/
structure Link : Prop where
  /-- (M) `deg [x] = deg x` -/
  pdeg_cls : ∀ x, C.pdeg (C.cls x) = C.deg x

variable {C}

@[simp] theorem divDeg_zero : C.divDeg 0 = 0 := by simp [divDeg]
@[simp] theorem divCls_zero : C.divCls 0 = 0 := by simp [divCls]

theorem divDeg_add (D E : Multiset C.Cl) : C.divDeg (D + E) = C.divDeg D + C.divDeg E := by
  simp [divDeg, Multiset.map_add, Multiset.sum_add]

theorem divCls_add (D E : Multiset C.Cl) : C.divCls (D + E) = C.divCls D + C.divCls E := by
  simp [divCls, Multiset.map_add, Multiset.sum_add]

theorem divCls_nsmul (n : ℕ) (D : Multiset C.Cl) : C.divCls (n • D) = n • C.divCls D := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, divCls_add, ih, succ_nsmul]

theorem divDeg_singleton (x : C.Cl) : C.divDeg {x} = C.deg x := by simp [divDeg]

theorem pdeg_divCls (hC : C.Link) (D : Multiset C.Cl) : C.pdeg (C.divCls D) = C.divDeg D := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons x D ih =>
    rw [← Multiset.singleton_add, divCls_add, divDeg_add, map_add, ih, divCls, divDeg]
    simp [hC.pdeg_cls, divDeg_singleton]

end DivCurve

/-- Reduction modulo a prime `ℓ` of good reduction: the closed points `Pt` and the divisor classes
`Pic'` of the special fibre, the reduction `red x` of a closed point (an effective divisor of the
special fibre, via the smooth model) and the reduction `redP` of divisor classes. -/
structure DivRed (C : DivCurve) : Type 1 where
  /-- closed points of the special fibre -/
  Pt : Type
  /-- divisor classes of the special fibre -/
  Pic' : Type
  [grp' : AddCommGroup Pic']
  /-- the class of a closed point of the special fibre -/
  cls' : Pt → Pic'
  /-- the reduction of a closed point -/
  red : C.Cl → Multiset Pt
  /-- the reduction of divisor classes -/
  redP : C.Pic →+ Pic'

attribute [instance] DivRed.grp'

namespace DivRed

variable {C : DivCurve} (R : DivRed C)

/-- The class of an effective divisor of the special fibre. -/
def divCls' (Z : Multiset R.Pt) : R.Pic' := (Z.map R.cls').sum

/-- (M) The reduction of the class of `x` is the class of the reduction of `x`. -/
structure Link : Prop where
  /-- (M) `red [x] = [x̄]` -/
  redP_cls : ∀ x, R.redP (C.cls x) = R.divCls' (R.red x)

variable {R}

theorem redP_divCls (hR : R.Link) (D : Multiset C.Cl) :
    R.redP (C.divCls D) = R.divCls' (D.bind R.red) := by
  induction D using Multiset.induction_on with
  | empty => simp [DivCurve.divCls, divCls']
  | cons x D ih =>
    rw [← Multiset.singleton_add, DivCurve.divCls_add, map_add, ih, Multiset.add_bind,
      Multiset.singleton_bind]
    simp [DivCurve.divCls, divCls', hR.redP_cls, Multiset.map_add, Multiset.sum_add]

end DivRed

/-- A group `G` acting on a curve by automorphisms over `ℚ`: on closed points and on divisor
classes. -/
structure DivAction (C : DivCurve) (G : Type) : Type where
  /-- the action on closed points -/
  act : G → C.Cl → C.Cl
  /-- the action on divisor classes -/
  actP : G → C.Pic →+ C.Pic

namespace DivAction

variable {C : DivCurve} {G : Type} [Group G] (A : DivAction C G)

/-- (M) The action is an action by automorphisms over `ℚ`: it is compatible with the group law,
preserves degrees and is compatible with taking classes. -/
structure Link : Prop where
  /-- (M) `(gh)x = g(hx)` -/
  act_mul : ∀ g h x, A.act (g * h) x = A.act g (A.act h x)
  /-- (M) automorphisms preserve degrees -/
  deg_act : ∀ g x, C.deg (A.act g x) = C.deg x
  /-- (M) the action on classes is induced by the action on points -/
  cls_act : ∀ g x, C.cls (A.act g x) = A.actP g (C.cls x)

/-- `∑_i g_i D` for a list `gs = [g_1, …, g_k]`. -/
def actD (gs : List G) (D : Multiset C.Cl) : Multiset C.Cl := (gs.map fun g => D.map (A.act g)).sum

/-- `∑_i g_i` on classes. -/
def sumP (gs : List G) : C.Pic →+ C.Pic := (gs.map A.actP).sum

/-- `α = ∑_i g_i - ∑_i g'_i` on classes. -/
def alpha (gs gs' : List G) : C.Pic →+ C.Pic := A.sumP gs - A.sumP gs'

variable {A}

@[simp] theorem actD_nil (D : Multiset C.Cl) : A.actD [] D = 0 := rfl

@[simp] theorem actD_cons (g : G) (gs : List G) (D : Multiset C.Cl) :
    A.actD (g :: gs) D = D.map (A.act g) + A.actD gs D := by simp [actD]

theorem divCls_map (hA : A.Link) (g : G) (D : Multiset C.Cl) :
    C.divCls (D.map (A.act g)) = A.actP g (C.divCls D) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons x D ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add,
      DivCurve.divCls_add, DivCurve.divCls_add, ih, map_add]
    simp [DivCurve.divCls, hA.cls_act]

theorem divDeg_map (hA : A.Link) (g : G) (D : Multiset C.Cl) :
    C.divDeg (D.map (A.act g)) = C.divDeg D := by
  simp only [DivCurve.divDeg, Multiset.map_map, Function.comp_def, hA.deg_act]

theorem divCls_actD (hA : A.Link) (gs : List G) (D : Multiset C.Cl) :
    C.divCls (A.actD gs D) = A.sumP gs (C.divCls D) := by
  induction gs with
  | nil => simp [sumP]
  | cons g gs ih => rw [actD_cons, DivCurve.divCls_add, divCls_map hA, ih]; simp [sumP]

theorem divDeg_actD (hA : A.Link) (gs : List G) (D : Multiset C.Cl) :
    C.divDeg (A.actD gs D) = gs.length * C.divDeg D := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [actD_cons, DivCurve.divDeg_add, divDeg_map hA, ih, List.length_cons]; ring

variable [Fintype G]

/-- The norm `N D = ∑_{g ∈ G} g D`. -/
def normD (A : DivAction C G) (D : Multiset C.Cl) : Multiset C.Cl :=
  D.bind fun x => (Finset.univ : Finset G).val.map fun g => A.act g x

/-- `h N D = N D`. -/
theorem normD_map (hA : A.Link) (h : G) (D : Multiset C.Cl) :
    (A.normD D).map (A.act h) = A.normD D := by
  unfold normD
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.map_map]
  have hpt : ∀ g : G, (A.act h ∘ fun g : G => A.act g x) g = (fun g : G => A.act g x) (h * g) := by
    intro g; simp only [Function.comp, hA.act_mul]
  rw [Multiset.map_congr rfl (fun g _ => hpt g)]
  have h1 := congrArg Finset.val (Finset.map_univ_equiv (Equiv.mulLeft h))
  rw [Finset.map_val] at h1
  have h2 : (Finset.univ : Finset G).val.map (fun g => (fun g : G => A.act g x) (h * g)) =
      ((Finset.univ : Finset G).val.map (Equiv.mulLeft h).toEmbedding).map
        (fun g : G => A.act g x) := by
    rw [Multiset.map_map]; rfl
  rw [h2, h1]

/-- `deg N D = #G · deg D`. -/
theorem divDeg_normD (hA : A.Link) (D : Multiset C.Cl) :
    C.divDeg (A.normD D) = Fintype.card G * C.divDeg D := by
  unfold normD DivCurve.divDeg
  rw [Multiset.map_bind, Multiset.sum_bind]
  have : ∀ x : C.Cl, ((Finset.univ : Finset G).val.map fun g => A.act g x).map C.deg =
      (Finset.univ : Finset G).val.map fun _ => C.deg x := by
    intro x; rw [Multiset.map_map]; exact Multiset.map_congr rfl fun g _ => hA.deg_act g x
  simp only [this, Multiset.map_const', Multiset.sum_replicate, Finset.card_val, Finset.card_univ,
    smul_eq_mul]
  rw [Multiset.sum_map_mul_left]

end DivAction

open DivCurve DivRed DivAction

/-- A finite set containing all the multiples of `c` forces `c` to be torsion. -/
theorem isOfFinAddOrder_of_finite_multiples' {M : Type*} [AddCommGroup M] {S : Set M}
    (hS : S.Finite) {c : M} (h : ∀ n : ℕ, n • c ∈ S) : IsOfFinAddOrder c := by
  rw [← finite_multiples]
  refine hS.subset ?_
  intro z hz
  obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp hz
  exact h n

/-- **`lem:stabgen`** for an abstract curve `C`, an abstract reduction `R` modulo a prime `ℓ` and
a finite group `G` acting on `C`. Let `α = ∑_{i ≤ k} g_i - ∑_{i ≤ k} g'_i` (`gs`, `gs'` of the same
length `k`) with `α J(ℚ)` finite (`hfin`), and let `D`, `E` be effective divisors over `ℚ` such
that `α` kills the class of the reduction of `D - E` (`hkill`). Suppose that reduction is injective
on `J(ℚ)_tors` (`red_inj`: `lem:torsion` a) for odd `ℓ`), and that effective divisors over `ℚ` of
the same degree `< gon` with the same class are equal (`closed`: `lem:closed`). If
`k (deg D + deg E) < gon`, then `∑ g_i D + ∑ g'_i E = ∑ g'_i D + ∑ g_i E`.

Proof (the paper's): put `T = D - E` and `N = ∑_{g ∈ G} g`. Then `α N = 0` and `#G · T - N T` has
degree `0`, so `#G · [α T] = α [#G · T - N T]` lies in the finite group `α J(ℚ)` together with all
its multiples, and `[α T]` is torsion. Its reduction is `0`, so `[α T] = 0`, and the two effective
divisors of degree `k (e + c) < gon` are linearly equivalent, hence equal. -/
theorem stabgen_abs {C : DivCurve} (hC : C.Link) {G : Type} [Group G] [Fintype G]
    {A : DivAction C G} (hA : A.Link) {R : DivRed C} (hR : R.Link)
    (red_inj : ∀ c ∈ C.J, IsOfFinAddOrder c → R.redP c = 0 → c = 0) {gon : ℕ}
    (closed : ∀ D₁ D₂ : Multiset C.Cl, C.divDeg D₁ = C.divDeg D₂ → C.divCls D₁ = C.divCls D₂ →
      C.divDeg D₁ < gon → D₁ = D₂)
    {gs gs' : List G} (hlen : gs.length = gs'.length) (hfin : (A.alpha gs gs' '' C.J).Finite)
    (D E : Multiset C.Cl)
    (hkill : R.divCls' ((A.actD gs D + A.actD gs' E).bind R.red) =
      R.divCls' ((A.actD gs' D + A.actD gs E).bind R.red))
    (hgon : gs.length * (C.divDeg D + C.divDeg E) < gon) :
    A.actD gs D + A.actD gs' E = A.actD gs' D + A.actD gs E := by
  set α := A.alpha gs gs' with hα
  set n := Fintype.card G with hn
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  set T := C.divCls D - C.divCls E with hT
  have hαT : α T = C.divCls (A.actD gs D + A.actD gs' E) - C.divCls (A.actD gs' D + A.actD gs E) := by
    simp only [hα, hT, alpha, AddMonoidHom.sub_apply, map_sub, divCls_add, divCls_actD hA]
    abel
  -- `α N = 0`
  have hαN : ∀ M : Multiset C.Cl, α (C.divCls (A.normD M)) = 0 := by
    intro M
    have key : ∀ l : List G, A.sumP l (C.divCls (A.normD M)) = l.length • C.divCls (A.normD M) := by
      intro l
      rw [← divCls_actD hA]
      have : A.actD l (A.normD M) = l.length • A.normD M := by
        induction l with
        | nil => simp
        | cons g l ih => rw [actD_cons, normD_map hA, ih, List.length_cons, succ_nsmul, add_comm]
      rw [this, divCls_nsmul]
    simp only [hα, alpha, AddMonoidHom.sub_apply, key, hlen, sub_self]
  -- `Y = n T - N T` has degree `0`
  set Y := n • T - (C.divCls (A.normD D) - C.divCls (A.normD E)) with hY
  have hYJ : ∀ m : ℕ, m • Y ∈ C.J := by
    intro m
    change C.pdeg (m • Y) = 0
    rw [map_nsmul, hY, hT, map_sub, map_nsmul, map_sub, map_sub, pdeg_divCls hC, pdeg_divCls hC,
      pdeg_divCls hC, pdeg_divCls hC, divDeg_normD hA, divDeg_normD hA]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  have hαY : ∀ m : ℕ, α (m • Y) = m • (n • α T) := by
    intro m
    rw [map_nsmul, hY, map_sub, map_sub, hαN, hαN, sub_zero, sub_zero, map_nsmul]
  have htor : IsOfFinAddOrder (α T) := by
    have h1 : IsOfFinAddOrder (n • α T) :=
      isOfFinAddOrder_of_finite_multiples' hfin (fun m => ⟨m • Y, hYJ m, hαY m⟩)
    exact h1.of_nsmul hn0
  have hdeg1 : C.divDeg (A.actD gs D + A.actD gs' E) = gs.length * (C.divDeg D + C.divDeg E) := by
    rw [divDeg_add, divDeg_actD hA, divDeg_actD hA, ← hlen]; ring
  have hdeg2 : C.divDeg (A.actD gs' D + A.actD gs E) = gs.length * (C.divDeg D + C.divDeg E) := by
    rw [divDeg_add, divDeg_actD hA, divDeg_actD hA, ← hlen]; ring
  have hαTJ : α T ∈ C.J := by
    change C.pdeg _ = 0
    rw [hαT, map_sub, pdeg_divCls hC, pdeg_divCls hC, hdeg1, hdeg2, sub_self]
  have hred0 : R.redP (α T) = 0 := by
    rw [hαT, map_sub, redP_divCls hR, redP_divCls hR, hkill, sub_self]
  have h0 := red_inj _ hαTJ htor hred0
  rw [hαT, sub_eq_zero] at h0
  exact closed _ _ (hdeg1.trans hdeg2.symm) h0 (by rw [hdeg1]; exact hgon)

end Paper57.Stage3.Lemmas
