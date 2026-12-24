import Paper57.Stage2.Global.Subcover
import Paper57.Stage2.Sieve.Inputs2

/-!
# Paper 57, Stage 2, track A2: `lem:stabgen`, `lem:stab` and `StabInputs`

One module (merged from the former `StabGen.lean`, `Stab.lean`, `Inputs.lean` and the common
lemmas of the applications, to keep the import graph shallow: Lake's traces grow by a factor of
about `2.5` per import level here, and a chain of ten levels overflowed the stack of `lake build`).

Manuscript `Overleaf manuscript` (c179ab2), `sections/02_notation.tex`, `lem:closed`, `lem:stabgen`,
`lem:stab` and the remark between them.

The models are those of tracks A and C, over one `X : X1Model`:
* track A: `F : F2Model`, `R : RedModel X F` (`RedLinkAt`, from `RedLink`), so the statements
  below are about `R.Dbar w`, `R.Zfull w`, `R.Cprime w`, i.e. about A's `Z`;
* track C: divisor classes `P : X1Pic X` (`X1PicLink`, `X1PicDia`), the reduction of classes
  `RP : X1RedPic P R` with `X1RedPicLink` (the (M) compatibility `redP_cls` of class reduction with
  `R.red`, and (E) `red_inj` = `lem:torsion` d)), the geometric points `G : X1Geom X`
  (`X1GeomLink`: the diamond action on closed points, `lem:CM`), the quotients `Q : X1Quot G`,
  the rational cusps `RC : RatCusps X` (`RatCuspLink`: free `Δ(p)`-action, lifting of the
  `𝔽₂`-rational cusps), and `lem:closed` in the form of `GlobalCoreBase.closed` (O).

## Results

* `stabgen` (`lem:stabgen` with `X = X₁(p)`, `G = Δ(p)`, `ℓ = 2`): for
  `α = ∑_{i ≤ k} ⟨g_i⟩ - ∑_{i ≤ k} ⟨g'_i⟩` with `α J₁(p)(ℚ)` finite, effective divisors `D`, `C` over
  `ℚ` such that `α` kills the class of the reduction of `D - C`, and `k (deg D + deg C) < gon`:
  `∑ g_i D + ∑ g'_i C = ∑ g'_i D + ∑ g_i C`. The proof is the paper's (the norm
  `N = ∑_{u ∈ (ℤ/p)^×} ⟨u⟩`, `α N = 0`, `lem:torsion` d), `lem:closed`).
* `stab` (`lem:stab`): for the trace divisor `D` of a witness `w`, `h = ⟨a⟩` with `(h - 1) J₁(p)(ℚ)`
  finite and `hZ = Z`, and `d + c < gon` (`c = deg C'`): `hD = D` and `hC = C` for the rational
  cuspidal divisor `C` lifting `C'`; `stab_dvd_c`: `ord(h) ∣ c`; `stab_dvd_deg`: `ord(h)` divides
  the degree of the closed point of `w` (with `lem:orbits`, `3 deg < p - 1`).
* `StabInputs X F R` (the models and the (E)/(O)/(M) facts), `StabFix F E rep113` ((F) stabiliser
  facts), `F2DiaLink` ((M)), `StabInputs.ofBase` (from track C's `GlobalCoreBase`),
  `alphaH_finite` (`lem:finite` for list elements).
* `stabgen_trace`: `stabgen` for the trace divisor and the lift `C` of `C'`, with the hypothesis
  on `Z` only; `stab_Z`: `lem:stab` with `ord(h) ∣ d - deg Z`.
-/

namespace Paper57.Stage2.Stab

section StabGenSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model}

/-! ## Group-ring elements given by lists of diamond operators -/

/-- `∑_i ⟨g_i⟩ D` for a list `gs = [g_1, …, g_k]`. -/
def actD (X : X1Model) {p : ℕ} (gs : List ℕ) (D : Multiset (X.Cl p)) : Multiset (X.Cl p) :=
  (gs.map fun g => D.map (X.dia g)).sum

/-- `∑_i ⟨g_i⟩` on `Pic p`. -/
def sumH (P : X1Pic X) (p : ℕ) (gs : List ℕ) : P.Pic p →+ P.Pic p := (gs.map (P.diaP p)).sum

/-- `α = ∑_i ⟨g_i⟩ - ∑_i ⟨g'_i⟩` on `Pic p`. -/
def alphaH (P : X1Pic X) (p : ℕ) (gs gs' : List ℕ) : P.Pic p →+ P.Pic p :=
  sumH P p gs - sumH P p gs'

@[simp] theorem actD_nil {p : ℕ} (D : Multiset (X.Cl p)) : actD X [] D = 0 := rfl

@[simp] theorem actD_cons {p : ℕ} (g : ℕ) (gs : List ℕ) (D : Multiset (X.Cl p)) :
    actD X (g :: gs) D = D.map (X.dia g) + actD X gs D := by
  simp [actD]

theorem actD_singleton {p : ℕ} (g : ℕ) (D : Multiset (X.Cl p)) :
    actD X [g] D = D.map (X.dia g) := by simp

theorem sumH_apply (P : X1Pic X) (p : ℕ) (gs : List ℕ) (c : P.Pic p) :
    sumH P p gs c = (gs.map fun g => P.diaP p g c).sum := by
  induction gs with
  | nil => simp [sumH]
  | cons g gs ih =>
    simp only [sumH, List.map_cons, List.sum_cons, AddMonoidHom.add_apply] at ih ⊢
    rw [ih]

theorem divCls_actD {P : X1Pic X} (hP : X1PicLink P) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {gs : List ℕ} (hgs : ∀ g ∈ gs, ¬ p ∣ g) (D : Multiset (X.Cl p)) :
    P.divCls (actD X gs D) = sumH P p gs (P.divCls D) := by
  induction gs with
  | nil => simp [sumH, X1Pic.divCls_zero]
  | cons g gs ih =>
    rw [actD_cons, P.divCls_add, hP.divCls_map_dia hp h5 (hgs g (List.mem_cons_self ..)),
      ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
    simp [sumH]

theorem divDeg_actD {P : X1Pic X} (hP : X1PicLink P) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {gs : List ℕ} (hgs : ∀ g ∈ gs, ¬ p ∣ g) (D : Multiset (X.Cl p)) :
    X.divDeg (actD X gs D) = gs.length * X.divDeg D := by
  induction gs with
  | nil => simp [X1Model.divDeg]
  | cons g gs ih =>
    rw [actD_cons, divDeg_add, hP.divDeg_map_dia hp h5 (hgs g (List.mem_cons_self ..)),
      ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
    simp only [List.length_cons]
    ring

theorem bind_actD {F : F2Model} {R : RedModel X F} {p : ℕ} (hR : RedLinkAt R p)
    {gs : List ℕ} (hgs : ∀ g ∈ gs, ¬ p ∣ g) (D : Multiset (X.Cl p)) :
    (actD X gs D).bind R.red = (gs.map fun g => (D.bind R.red).map (F.dia g)).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [actD_cons, Multiset.add_bind, bind_map_dia hR (hgs g (List.mem_cons_self ..)),
      ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
    simp

/-! ## The norm `N = ∑_{u ∈ (ℤ/p)^×} ⟨u⟩` on effective divisors -/

section Norm

variable {p : ℕ} [NeZero p]

/-- `N D = ∑_{u ∈ (ℤ/pℤ)^×} ⟨u⟩ D` (twice the norm of `Δ(p)`). -/
noncomputable def normD (X : X1Model) (D : Multiset (X.Cl p)) : Multiset (X.Cl p) :=
  D.bind fun x => (Finset.univ : Finset (ZMod p)ˣ).val.map fun u : (ZMod p)ˣ => X.dia (u : ZMod p).val x

theorem not_dvd_val (hp : p.Prime) (u : (ZMod p)ˣ) : ¬ p ∣ (u : ZMod p).val := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have : (((u : ZMod p).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [ZMod.natCast_zmod_val] at this
  exact u.ne_zero this

/-- `⟨g⟩ N D = N D`. -/
theorem normD_map_dia {G : X1Geom X} (hG : X1GeomLink G) (hp : p.Prime) (h5 : 5 ≤ p) {g : ℕ}
    (hg : ¬ p ∣ g) (D : Multiset (X.Cl p)) : (normD X D).map (X.dia g) = normD X D := by
  have : Fact p.Prime := ⟨hp⟩
  have hg0 : (g : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set U : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg0
  unfold normD
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.map_map]
  have hpt : ∀ u : (ZMod p)ˣ, (X.dia g ∘ fun u : (ZMod p)ˣ => X.dia (u : ZMod p).val x) u =
      (fun u : (ZMod p)ˣ => X.dia (u : ZMod p).val x) (U * u) := by
    intro u
    simp only [Function.comp]
    rw [← hG.dia_mul_cl hp h5 hg (not_dvd_val hp u)]
    refine hG.dia_congr_cl hp h5 (not_dvd_val hp (U * u)) (Or.inl ?_) x
    rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul,
      Units.val_mk0]
  rw [Multiset.map_congr rfl (fun u _ => hpt u)]
  have h1 := congrArg Finset.val (Finset.map_univ_equiv (Equiv.mulLeft U))
  rw [Finset.map_val] at h1
  have h2 : (Finset.univ : Finset (ZMod p)ˣ).val.map (fun u => (fun u : (ZMod p)ˣ =>
      X.dia (u : ZMod p).val x) (U * u)) = ((Finset.univ : Finset (ZMod p)ˣ).val.map
      (Equiv.mulLeft U).toEmbedding).map (fun u : (ZMod p)ˣ => X.dia (u : ZMod p).val x) := by
    rw [Multiset.map_map]; rfl
  rw [h2, h1]

omit [NeZero p] in
theorem divDeg_bind (f : X.Cl p → Multiset (X.Cl p)) (D : Multiset (X.Cl p)) :
    X.divDeg (D.bind f) = (D.map fun x => X.divDeg (f x)).sum := by
  unfold X1Model.divDeg
  rw [Multiset.map_bind, Multiset.sum_bind]

/-- `deg N D = #(ℤ/pℤ)^× · deg D`. -/
theorem divDeg_normD {P : X1Pic X} (hP : X1PicLink P) (hp : p.Prime) (h5 : 5 ≤ p)
    (D : Multiset (X.Cl p)) :
    X.divDeg (normD X D) = Fintype.card (ZMod p)ˣ * X.divDeg D := by
  unfold normD
  rw [divDeg_bind]
  have : ∀ x : X.Cl p, X.divDeg ((Finset.univ : Finset (ZMod p)ˣ).val.map
      fun u : (ZMod p)ˣ => X.dia (u : ZMod p).val x) = Fintype.card (ZMod p)ˣ * X.deg x := by
    intro x
    unfold X1Model.divDeg
    rw [Multiset.map_map]
    rw [Multiset.map_congr rfl (fun u _ => by
      simp only [Function.comp]; exact hP.dia_deg hp h5 _ x (not_dvd_val hp u))]
    simp [Finset.card_univ]
  rw [Multiset.map_congr rfl (fun x _ => this x)]
  unfold X1Model.divDeg
  rw [Multiset.sum_map_mul_left]

end Norm

/-! ## `lem:stabgen` -/

/-- **`lem:stabgen`** for `X = X₁(p)`, `G = Δ(p)`, `ℓ = 2` (reduction modulo `2` is injective on
`J₁(p)(ℚ)_tors` by `lem:torsion` d), the field `red_inj` of `X1RedPicLink`). Let
`α = ∑_{i=1}^k ⟨g_i⟩ - ∑_{i=1}^k ⟨g'_i⟩` (`gs`, `gs'` of the same length `k`) with `α J₁(p)(ℚ)`
finite, and let `D`, `C` be effective divisors over `ℚ` such that `α` kills the class of the
reduction of `D - C` (`hkill`: the reductions of `∑ g_i D + ∑ g'_i C` and `∑ g'_i D + ∑ g_i C`
have the same class on `X₁(p)_{𝔽₂}`). If `gon > k (deg D + deg C)`, then
`∑ g_i D + ∑ g'_i C = ∑ g'_i D + ∑ g_i C`.

Proof (the paper's): put `T = D - C` and `N = ∑_{u ∈ (ℤ/p)^×} ⟨u⟩`. Then `α N = 0` and
`n T - N T` (`n = #(ℤ/p)^×`) has degree `0`, so `n [α T] = α [n T - N T]` lies in the finite group
`α J₁(p)(ℚ)` together with all its multiples, and `[α T]` is torsion. Its reduction is `0`, so
`[α T] = 0`, and the two effective divisors of degree `k (e + c) < gon` are linearly equivalent,
hence equal (`lem:closed`). -/
theorem stabgen {P : X1Pic X} (hP : X1PicLink P) {G : X1Geom X} (hG : X1GeomLink G)
    {F : F2Model} {R : RedModel X F} {RP : X1RedPic P R} {p : ℕ} (hRP : X1RedPicLink RP p)
    {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (hp : p.Prime) (h5 : 5 ≤ p) {gs gs' : List ℕ} (hlen : gs.length = gs'.length)
    (hgs : ∀ g ∈ gs, ¬ p ∣ g) (hgs' : ∀ g ∈ gs', ¬ p ∣ g)
    (hfin : (alphaH P p gs gs' '' P.J p).Finite) (D C : Multiset (X.Cl p))
    (hkill : RP.divClsF ((actD X gs D + actD X gs' C).bind R.red) =
      RP.divClsF ((actD X gs' D + actD X gs C).bind R.red))
    (hgon : gs.length * (X.divDeg D + X.divDeg C) < gon p) :
    actD X gs D + actD X gs' C = actD X gs' D + actD X gs C := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set α := alphaH P p gs gs' with hα
  set n := Fintype.card (ZMod p)ˣ with hn
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  set T := P.divCls D - P.divCls C with hT
  -- `α T` as a difference of classes of effective divisors
  have hαT : α T = P.divCls (actD X gs D + actD X gs' C) - P.divCls (actD X gs' D + actD X gs C) := by
    simp only [hα, hT, alphaH, AddMonoidHom.sub_apply, map_sub, P.divCls_add,
      divCls_actD hP hp h5 hgs, divCls_actD hP hp h5 hgs']
    abel
  -- `α N = 0` on classes of norms
  have hαN : ∀ M : Multiset (X.Cl p), α (P.divCls (normD X M)) = 0 := by
    intro M
    have key : ∀ (l : List ℕ), (∀ g ∈ l, ¬ p ∣ g) →
        sumH P p l (P.divCls (normD X M)) = l.length • P.divCls (normD X M) := by
      intro l hl
      rw [← divCls_actD hP hp h5 hl]
      have : actD X l (normD X M) = l.length • normD X M := by
        induction l with
        | nil => simp
        | cons g l ih =>
          rw [actD_cons, normD_map_dia hG hp h5 (hl g (List.mem_cons_self ..)),
            ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')), List.length_cons, succ_nsmul,
            add_comm]
      rw [this, P.divCls_nsmul]
    simp only [hα, alphaH, AddMonoidHom.sub_apply, key gs hgs, key gs' hgs', hlen, sub_self]
  -- `Y = n T - N T` has degree `0`
  set Y := n • T - (P.divCls (normD X D) - P.divCls (normD X C)) with hY
  have hYJ : ∀ m : ℕ, m • Y ∈ P.J p := by
    intro m
    change P.pdeg p (m • Y) = 0
    rw [map_nsmul, hY, hT, map_sub, map_nsmul, map_sub, map_sub, hP.pdeg_divCls hp h5,
      hP.pdeg_divCls hp h5, hP.pdeg_divCls hp h5, hP.pdeg_divCls hp h5, divDeg_normD hP hp h5,
      divDeg_normD hP hp h5]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  have hαY : ∀ m : ℕ, α (m • Y) = m • (n • α T) := by
    intro m
    rw [map_nsmul, hY, map_sub, map_sub, hαN, hαN, sub_zero, sub_zero, map_nsmul]
  -- `α T` is torsion
  have htor : IsOfFinAddOrder (α T) := by
    have h1 : IsOfFinAddOrder (n • α T) :=
      isOfFinAddOrder_of_finite_multiples hfin (fun m => ⟨m • Y, hYJ m, hαY m⟩)
    exact h1.of_nsmul hn0
  -- degrees
  have hdeg1 : X.divDeg (actD X gs D + actD X gs' C) = gs.length * (X.divDeg D + X.divDeg C) := by
    rw [divDeg_add, divDeg_actD hP hp h5 hgs, divDeg_actD hP hp h5 hgs', ← hlen]; ring
  have hdeg2 : X.divDeg (actD X gs' D + actD X gs C) = gs.length * (X.divDeg D + X.divDeg C) := by
    rw [divDeg_add, divDeg_actD hP hp h5 hgs, divDeg_actD hP hp h5 hgs', ← hlen]; ring
  have hαTJ : α T ∈ P.J p := by
    change P.pdeg p _ = 0
    rw [hαT, map_sub, hP.pdeg_divCls hp h5, hP.pdeg_divCls hp h5, hdeg1, hdeg2, sub_self]
  -- its reduction is `0`
  have hred0 : RP.redP p (α T) = 0 := by
    rw [hαT, map_sub, redP_divCls hRP, redP_divCls hRP, hkill, sub_self]
  have h0 := hRP.red_inj _ hαTJ htor hred0
  rw [hαT, sub_eq_zero] at h0
  exact closed hp h5 _ _ (hdeg1.trans hdeg2.symm) h0 (by rw [hdeg1]; exact hgon)


end StabGenSec

section StabSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model}

/-! ## Free cyclic actions on multisets -/

/-- If `f` preserves multiplicities (`count (f y) M = count y M`) and every point of `M` has exact
period `o`, then `o ∣ card M`. -/
theorem dvd_card_of_count {α : Type*} [DecidableEq α] {f : α → α} {o : ℕ} (ho : 0 < o) :
    ∀ M : Multiset α, (∀ y, Multiset.count (f y) M = Multiset.count y M) →
      (∀ y ∈ M, ∀ k, f^[k] y = y ↔ o ∣ k) → o ∣ Multiset.card M := by
  intro M
  induction h : Multiset.card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    intro hc hper
    rcases Multiset.empty_or_exists_mem M with rfl | ⟨y, hy⟩
    · rw [← h]; simp
    have hmemf : ∀ z, f z ∈ M ↔ z ∈ M := fun z => by
      rw [← Multiset.count_pos, hc, Multiset.count_pos]
    set s := M.toFinset with hsdef
    have hmaps : ∀ z ∈ s, f z ∈ s := by
      intro z hz
      rw [Multiset.mem_toFinset] at hz ⊢
      exact (hmemf z).mpr hz
    have hs := free_orbit_dvd ho s hmaps (fun z hz => hper z (Multiset.mem_toFinset.mp hz))
    have hsval : s.val = M.dedup := Multiset.toFinset_val M
    have hle : s.val ≤ M := by rw [hsval]; exact Multiset.dedup_le M
    set M' := M - s.val with hM'
    have hcardle : s.card ≤ Multiset.card M := Multiset.card_le_card hle
    have hcard : Multiset.card M' = Multiset.card M - s.card := Multiset.card_sub hle
    have hspos : 0 < s.card := Finset.card_pos.mpr ⟨y, Multiset.mem_toFinset.mpr hy⟩
    have hc' : ∀ z, Multiset.count (f z) M' = Multiset.count z M' := by
      intro z
      rw [hM', Multiset.count_sub, Multiset.count_sub, hsval, Multiset.count_dedup,
        Multiset.count_dedup, hc]
      by_cases hz : z ∈ M
      · simp only [(hmemf z).mpr hz, hz, ↓reduceIte]
      · have hfz : f z ∉ M := fun h' => hz ((hmemf z).mp h')
        simp only [hfz, hz, ↓reduceIte]
    have hper' : ∀ z ∈ M', ∀ k, f^[k] z = z ↔ o ∣ k := fun z hz =>
      hper z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)
    have h1 := ih (Multiset.card M') (by omega) M' rfl hc' hper'
    have : n = Multiset.card M' + s.card := by omega
    rw [this]
    exact Nat.dvd_add h1 hs

/-- `⟨a⟩` is injective on the closed points of `X₁(p)` (its inverse is `⟨a^{p-2}⟩`). -/
theorem dia_injective {G : X1Geom X} (hG : X1GeomLink G) {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬ p ∣ a) : Function.Injective (X.dia (p := p) a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set b := a ^ (p - 2) with hb
  have hbd : ¬ p ∣ b := fun h => ha (hp.dvd_of_dvd_pow h)
  have hinv : ((b * a : ℕ) : ZMod p) = 1 := by
    rw [hb, Nat.cast_mul, Nat.cast_pow, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  intro x y hxy
  have h1 : ∀ z : X.Cl p, X.dia b (X.dia a z) = z := fun z => by
    rw [← hG.dia_mul_cl hp h5 hbd ha z]
    exact hG.dia_pm1_cl hp h5 (Or.inl ((mod_eq_one_iff hp2 _).mpr hinv)) z
  rw [← h1 x, ← h1 y, hxy]

/-- `⟨1⟩` is the identity on divisors. -/
theorem map_dia_one {G : X1Geom X} (hG : X1GeomLink G) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (M : Multiset (X.Cl p)) : M.map (X.dia 1) = M := by
  conv_rhs => rw [← Multiset.map_id M]
  exact Multiset.map_congr rfl
    (fun x _ => hG.dia_pm1_cl hp h5 (Or.inl (Nat.one_mod_eq_one.mpr (by omega))) x)

/-- The multiplicity `d / [ℚ(x) : ℚ]` of the trace divisor is positive. -/
theorem trace_mult_pos (hX : X1Link X) {d p : ℕ} (w : PointOfOrder d p) :
    0 < d / X.deg (X.pt w) := by
  have h1 := hX.pt_deg_dvd w
  have h2 := hX.deg_pos (X.pt w)
  have hdpos : 0 < d := by
    have hpos : 0 < Module.finrank ℚ w.K := Module.finrank_pos
    rwa [w.finrank_eq] at hpos
  exact Nat.div_pos (Nat.le_of_dvd hdpos h1) h2

/-- If `⟨a⟩ D = D` for the trace divisor `D`, then `⟨a⟩` fixes the closed point of `w`. -/
theorem fix_pt_of_trace (hX : X1Link X) {d p a : ℕ} (w : PointOfOrder d p)
    (h : (X.trace w).map (X.dia a) = X.trace w) : X.dia a (X.pt w) = X.pt w := by
  have hm := trace_mult_pos hX w
  unfold X1Model.trace at h
  rw [Multiset.map_replicate] at h
  have hmem : X.dia a (X.pt w) ∈ Multiset.replicate (d / X.deg (X.pt w)) (X.pt w) := by
    rw [← h]; exact Multiset.mem_replicate.mpr ⟨hm.ne', rfl⟩
  exact Multiset.eq_of_mem_replicate hmem

/-! ## `lem:stab` -/

/-- **`lem:stab`** (first part): for the trace divisor `D` of `w`, `h = ⟨a⟩` with
`(h - 1) J₁(p)(ℚ)` finite (`DiamondFinite`) and `hZ = Z`, and `d + c < gon` (`c = deg C'`), we have
`hD = D`, and the rational cuspidal divisor `C` lifting `C'` satisfies `hC = C`.

Proof (the paper's): `D̄ - C̄ = Z` is fixed by `h`, so `stabgen` (`k = 1`, `α = h - 1`, `e = d`)
gives `hD + C = D + hC`; as `D` has no cusps, `C` is cuspidal and `Δ(p)` preserves the cusps,
`hD = D` and `hC = C`. -/
theorem stab {P : X1Pic X} (hP : X1PicLink P) (hPD : X1PicDia P) {G : X1Geom X}
    (hG : X1GeomLink G) (hX : X1Link X) {F : F2Model} {R : RedModel X F} {RC : RatCusps X}
    {RP : X1RedPic P R} {p : ℕ} (hR : RedLinkAt R p) (hRC : RatCuspLink RC R p)
    (hRP : X1RedPicLink RP p) {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) (hfin : P.DiamondFinite p a)
    {d : ℕ} (w : PointOfOrder d p) (hZ : (R.Zfull w).map (F.dia a) = R.Zfull w)
    (hgon : d + F.divDeg (R.Cprime w) < gon p) :
    (X.trace w).map (X.dia a) = X.trace w ∧
      ∃ C : Multiset (X.Cl p), (∀ c ∈ C, RC.IsRat c) ∧ C.bind R.red = R.Cprime w ∧
        C.map (X.dia a) = C := by
  classical
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun y hy => (Multiset.mem_filter.mp hy).2)
  have h1p : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hfin' : (alphaH P p [a] [1] '' P.J p).Finite := by
    have : ⇑(alphaH P p [a] [1]) = fun c => P.diaP p a c - c := by
      funext c
      simp [alphaH, sumH, hPD.diaP_one hp h5]
    rw [this]; exact hfin
  set D := X.trace w with hDdef
  have hCdeg : X.divDeg C = F.divDeg (R.Cprime w) := by
    rw [← divDeg_bind_red hR C, hCred]
  have key := stabgen hP hG hRP closed hp h5 (gs := [a]) (gs' := [1]) rfl
    (by simpa using ha) (by simpa using h1p) hfin' D C ?kill ?gon
  case kill =>
    simp only [actD_singleton, map_dia_one hG hp h5]
    congr 1
    rw [Multiset.add_bind, Multiset.add_bind, bind_map_dia hR ha, bind_map_dia hR ha, hCred]
    change (R.Dbar w).map (F.dia a) + R.Cprime w = R.Dbar w + (R.Cprime w).map (F.dia a)
    rw [R.Dbar_eq, Multiset.map_add, hZ, add_assoc, add_comm ((R.Cprime w).map (F.dia a)),
      ← add_assoc]
  case gon =>
    rw [hX.trace_deg w, hCdeg]; simpa using hgon
  simp only [actD_singleton, map_dia_one hG hp h5] at key
  -- separate the non-cuspidal and the cuspidal parts
  have hncD : ∀ y ∈ D, ¬ X.IsCusp y := hX.trace_not_cusp w
  have hncaD : ∀ y ∈ D.map (X.dia a), ¬ X.IsCusp y := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hy
    exact hRC.dia_noncusp a y' ha (hncD y' hy')
  have hratC : ∀ c ∈ C, X.IsCusp c := fun c hc => hRC.rat_cusp c (hCrat c hc)
  have hrataC : ∀ c ∈ C.map (X.dia a), RC.IsRat c := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp hc
    exact hRC.rat_dia a c' ha (hCrat c' hc')
  have hcaC : ∀ c ∈ C.map (X.dia a), X.IsCusp c := fun c hc => hRC.rat_cusp c (hrataC c hc)
  have hnc := congrArg (Multiset.filter fun y => ¬ X.IsCusp y) key
  have hcu := congrArg (Multiset.filter X.IsCusp) key
  simp only [Multiset.filter_add] at hnc hcu
  rw [Multiset.filter_eq_self.mpr hncaD, Multiset.filter_eq_self.mpr hncD,
    Multiset.filter_eq_nil.mpr (fun c hc h => h (hratC c hc)),
    Multiset.filter_eq_nil.mpr (fun c hc h => h (hcaC c hc)), add_zero, add_zero] at hnc
  rw [Multiset.filter_eq_nil.mpr hncaD, Multiset.filter_eq_nil.mpr hncD,
    Multiset.filter_eq_self.mpr hratC, Multiset.filter_eq_self.mpr hcaC, zero_add,
    zero_add] at hcu
  exact ⟨hnc, C, hCrat, hCred, hcu.symm⟩

/-- **`lem:stab`**, last sentence: `ord(h) ∣ c`. -/
theorem stab_dvd_c {P : X1Pic X} (hP : X1PicLink P) (hPD : X1PicDia P) {G : X1Geom X}
    (hG : X1GeomLink G) (hX : X1Link X) {F : F2Model} {R : RedModel X F} {RC : RatCusps X}
    {RP : X1RedPic P R} {p : ℕ} (hR : RedLinkAt R p) (hRC : RatCuspLink RC R p)
    (hRP : X1RedPicLink RP p) {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) (hfin : P.DiamondFinite p a)
    {d : ℕ} (w : PointOfOrder d p) (hZ : (R.Zfull w).map (F.dia a) = R.Zfull w)
    (hgon : d + F.divDeg (R.Cprime w) < gon p) :
    ordDelta p a ∣ F.divDeg (R.Cprime w) := by
  classical
  obtain ⟨-, C, hCrat, hCred, hCa⟩ :=
    stab hP hPD hG hX hR hRC hRP closed hp h5 ha hfin w hZ hgon
  have hcard : F.divDeg (R.Cprime w) = Multiset.card C := by
    rw [← hCred, divDeg_bind_red hR C]
    unfold X1Model.divDeg
    rw [Multiset.map_congr rfl (fun c hc => hRC.rat_deg c (hCrat c hc))]
    simp
  rw [hcard]
  have hinj := dia_injective hG hp h5 ha
  refine dvd_card_of_count (f := X.dia a) (ordDelta_spec hp ha).1 C ?_ ?_
  · intro y
    conv_lhs => rw [← hCa]
    exact Multiset.count_map_eq_count' _ _ hinj y
  · intro y hy k
    have hgk : ¬ p ∣ a ^ k := fun h => ha (hp.dvd_of_dvd_pow h)
    rw [hG.dia_iterate_cl hp h5 ha y k, ← (ordDelta_spec hp ha).2 k]
    exact ⟨hRC.rat_free _ y hgk (hCrat y hy), fun h => hG.dia_pm1_cl hp h5 h y⟩

/-- **`lem:stab` with `lem:orbits`**: `ord(h)` divides the degree `n` of the closed point of `w`
if `3n < p - 1`. -/
theorem stab_dvd_deg {P : X1Pic X} (hP : X1PicLink P) (hPD : X1PicDia P) {G : X1Geom X}
    (hG : X1GeomLink G) (hX : X1Link X) {F : F2Model} {R : RedModel X F} {RC : RatCusps X}
    {RP : X1RedPic P R} {p : ℕ} (hR : RedLinkAt R p) (hRC : RatCuspLink RC R p)
    (hRP : X1RedPicLink RP p) {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) (hfin : P.DiamondFinite p a)
    {d : ℕ} (w : PointOfOrder d p) (hZ : (R.Zfull w).map (F.dia a) = R.Zfull w)
    (hgon : d + F.divDeg (R.Cprime w) < gon p) (h3 : 3 * X.deg (X.pt w) < p - 1) :
    ordDelta p a ∣ X.deg (X.pt w) := by
  obtain ⟨hD, -⟩ := stab hP hPD hG hX hR hRC hRP closed hp h5 ha hfin w hZ hgon
  exact orbits hG hp h5 ha ⟨X.pt w, hX.pt_not_cusp w, rfl, fix_pt_of_trace hX w hD⟩ h3


end StabSec

/-! ## `StabInputs`, the inputs of the `lem:stab` arguments

`StabInputs X F R` collects, over track A's `X : X1Model`, `F : F2Model`, `R : RedModel X F`, the
models and facts used by `lem:stabgen`/`lem:stab` and their applications in Sections 5 and 6:

* track C's divisor classes `P : X1Pic X` (`X1PicLink`, `X1PicDia`), geometric points
  `G : X1Geom X` (`X1GeomLink`), the quotients `Q : X1Quot G` (`X1QuotLink`) with Mazur's theorem
  (`mazur`, (E)), rational cusps `RC` (`RatCuspLink`, at every prime `p ≥ 5`), the
  reduction of classes `RP : X1RedPic P R` (`X1RedPicLink`, at every prime `p ≥ 5`: the (M)
  compatibility `redP_cls` of class reduction with `R.red`, and (E) `red_inj` = `lem:torsion` d));
* the strange characters `IsStrange` with `strange_even` (M, definition) and `strange_orders`
  ((E/F) `[DSt, Table 2]`), `lem:finite` in its general form (`lem_finite_gen`, (E)) and its last
  sentence (`J1_finite`, (E) `[DKSS, Proposition 3.1]`) — the same fields as track C's
  `GlobalCoreBase`;
* `gon` with `gon_bound` ((E) `prop:gonality` a)) and the four values of `prop:gonality` b)
  (`gon_37`, `gon_41`, `gon_43`, `gon_47`, (E)), and `closed` ((O) `lem:closed`);
* on `X₁(p)_{𝔽₂}`: `fdia` ((M) the diamond operators form an action of `(ℤ/pℤ)^×`) and `frob2`
  ((O) `lem:frob2`).

`StabFix F E rep113` collects the (F) facts that a given `h` fixes the exceptional closed points
(`audit11/stabilizers.m`, `degree19/stabilizers.m`, and the orbit length `28` of the generic
`O₈` at `113`).

`StabInputs.ofBase` builds `StabInputs B.X F R` from track C's `GlobalCoreBase B` (sharing all its
fields), the rational cusps and class reduction at every prime, the values `gon 37`, `gon 41`,
`gon 43`, `fdia` and `frob2`.
-/


section InputsSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

/-- (M) The diamond operators on the closed points of `X₁(p)_{𝔽₂}` form an action of `(ℤ/pℤ)^×`
(`⟨1⟩ = 1`, `⟨ab⟩ = ⟨a⟩⟨b⟩`), for primes `p ≥ 5`. -/
structure F2DiaLink (F : F2Model) : Prop where
  dia_one : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, F.dia 1 y = y
  dia_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (y : F.Pt p), ¬ p ∣ a → ¬ p ∣ b →
    F.dia (a * b) y = F.dia a (F.dia b y)
  /-- `⟨a⟩` depends only on `a mod p` -/
  dia_mod : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : F.Pt p), F.dia a y = F.dia (a % p) y

/-- The inputs of the `lem:stab` arguments, over the shared models `X`, `F`, `R`. Categories:
(E) external theorem, (O) original theory of the paper, (M) model comparison, (F) finite evidence.
-/
structure StabInputs (X : X1Model) (F : F2Model) (R : RedModel X F) : Type 1 where
  /-- Abstract data: divisor classes over `ℚ` (track C's model). -/
  P : X1Pic X
  /-- (M, and (E) for `T₂ c₀`) track C's `X1PicLink`. -/
  pic : X1PicLink P
  /-- (M) `⟨1⟩ = 1`, `⟨ab⟩ = ⟨a⟩⟨b⟩` on `Pic p`. -/
  picDia : X1PicDia P
  /-- Abstract data: geometric points (track C's model). -/
  G : X1Geom X
  /-- (M, E, O) track C's `X1GeomLink` (closed points are Galois orbits, the diamond action,
  `lem:CM`). -/
  geom : X1GeomLink G
  /-- Abstract data: `X₀(p)`, `X_H` and the quotient maps (track C's model). -/
  Q : X1Quot G
  /-- (M) track C's `X1QuotLink`. -/
  quot : X1QuotLink Q
  /-- (E) Mazur `[mazur78, Theorem 1]` on the model's `X₀(p)` (as in `GlobalCoreBase`). -/
  mazur : ∀ p, p.Prime → X0Rat Q p → p ∈ mazurPrimes
  /-- Abstract data: the rational cusps (track C's model). -/
  RC : RatCusps X
  /-- (M) track C's `RatCuspLink` at every prime `p ≥ 5` (rational cusps are cusps of degree `1`,
  permuted freely by `Δ(p)`, `Δ(p)` preserves the non-cuspidal points, and every
  `𝔽₂`-rational cusp is the reduction of a rational cusp). -/
  ratCusp : ∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p
  /-- Abstract data: divisor classes on `X₁(p)_{𝔽₂}` and the reduction of classes. -/
  RP : X1RedPic P R
  /-- (M) `redP_cls` (the reduction of the class of `x` is the class of `R.red x`) and (E)
  `red_inj` (`lem:torsion` d), `[NNWZZ, Theorem 1.6]`), at every prime `p ≥ 5`. -/
  redPic : ∀ p, p.Prime → 5 ≤ p → X1RedPicLink RP p
  /-- Abstract data: the strange characters (as in `GlobalCoreBase`). -/
  IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop
  /-- (M, definition) strange characters are even. -/
  strange_even : ∀ p (χ : DirichletCharacter ℂ p), IsStrange p χ → χ.Even
  /-- (E/F) `[DSt, Proposition 5.2 and Table 2]` (as in `GlobalCoreBase`). -/
  strange_orders : ∀ p, p.Prime → p < 10 ^ 5 → ∀ n,
    (∃ χ : DirichletCharacter ℂ p, IsStrange p χ ∧ orderOf χ = n) ↔
      n ∈ (strangeRaw.lookup p).getD []
  /-- (E) `lem:finite` for `H` trivial, general form (as in `GlobalCoreBase`). -/
  lem_finite_gen : LemFiniteGen P IsStrange
  /-- (E) `lem:finite`, last sentence (`[DKSS, Proposition 3.1]`). -/
  J1_finite : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (P.J p).Finite
  /-- Abstract data: `gon p = gon_ℚ X₁(p)`. -/
  gon : ℕ → ℕ
  /-- (E) `prop:gonality` a). -/
  gon_bound : ∀ p, p.Prime → 5 ≤ p → p ^ 2 - 1 ≤ 120 * gon p
  /-- (E) `prop:gonality` b) (`[DvH, Table 1]`). -/
  gon_37 : gon 37 = 18
  /-- (E) `prop:gonality` b) (`[varivoda, Theorem D]`). -/
  gon_41 : gon 41 = 22
  /-- (E) `prop:gonality` b) (`[varivoda, Theorem D]`). -/
  gon_43 : gon 43 = 24
  /-- (E) `prop:gonality` b) (`[varivoda, Theorem D]`). -/
  gon_47 : gon 47 = 29
  /-- (O) `lem:closed` for `X₁(p)` over `ℚ` (as in `GlobalCoreBase`). -/
  closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
    X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂
  /-- (M) the diamond action on `X₁(p)_{𝔽₂}`. -/
  fdia : F2DiaLink F
  /-- (O) `lem:frob2`: `⟨2⟩` fixes every supersingular closed point and every non-rational cusp of
  `X₁(p)_{𝔽₂}`. -/
  frob2 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p,
    (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) → F.dia 2 y = y

/-- (F) The stabiliser facts used in the `lem:stab` arguments for the exceptional ordinary points of
Table 7 (the paper: "All the statements that `h` fixes a closed point of `X₁(p)_{𝔽₂}`, apart from
those that follow from `lem:frob2`, are checked on the elliptic curves representing these
points", `degree19/stabilizers.m`, `audit11/stabilizers.m`). -/
structure StabFix (F : F2Model) (E : ExcSets F) (rep113 : ℕ → F.Pt 113) : Prop where
  /-- (F) `O₆` at `37`: closed points of degree `6` fixed by `⟨8⟩` (proof of `prop:37`). -/
  o6 : ∀ y ∈ E.O6_37, F.dia 8 y = y ∧ F.deg y = 6
  /-- (F) `O₉` at `37`: closed points of degree `9` fixed by `⟨4⟩`. -/
  o9 : ∀ y ∈ E.O9_37, F.dia 4 y = y ∧ F.deg y = 9
  /-- (F) the first orbit of `O₁₀` at `37`: closed points of degree `10` fixed by `⟨6⟩`. -/
  o10a : ∀ y ∈ E.O10a_37, F.dia 6 y = y ∧ F.deg y = 10
  /-- (F) `O₁₂` at `43`: closed points of degree `12` fixed by `⟨37⟩` (proof of `prop:43`). -/
  o12_43 : ∀ y ∈ E.O12_43, F.dia 37 y = y ∧ F.deg y = 12
  /-- (F) `O₁₄` at `43` consists of closed points of degree `14` (census at `43`). -/
  o14_43_deg : ∀ y ∈ E.O14_43, F.deg y = 14
  /-- (F) the two orbits `O₁₅` at `43`: closed points of degree `15` fixed by `⟨37⟩`. -/
  o15_43 : ∀ y ∈ E.O15_43, F.dia 37 y = y ∧ F.deg y = 15
  /-- (F) `O₂₀` at `61`: closed points of degree `20`, pullbacks from `X₁(61)/⟨3⟩`
  (`degree21/relative61_o20.m`), so fixed by `⟨3⟩` (proof of `prop:61`). -/
  o20_61 : ∀ y ∈ E.O20_61, F.dia 3 y = y ∧ F.deg y = 20
  /-- (F) `O₈` at `113`: closed points fixed by `h₈ = ⟨40⟩` (proof of `prop:113`). -/
  o8 : ∀ y ∈ E.O8_113, F.dia 40 y = y
  /-- (F) the generic `O₈` at `113` (the orbit of census source `3`, of length `28`): its
  stabiliser in `Δ(113)` has order `2`, so it is generated by `⟨2⟩^7 = ⟨128⟩` (`128 ≡ 15`,
  the element of order `2`); `degree22/support_coverage.json`, case 351. -/
  gen8 : F.dia 128 (rep113 3) = rep113 3

/-- `StabInputs` from track C's `GlobalCoreBase` (all the shared fields are taken from `B`). -/
def StabInputs.ofBase (B : GlobalCoreBase) (F : F2Model) (R : RedModel B.X F) (RC : RatCusps B.X)
    (ratCusp : ∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p) (RP : X1RedPic B.P R)
    (redPic : ∀ p, p.Prime → 5 ≤ p → X1RedPicLink RP p) (gon_37 : B.gon 37 = 18)
    (gon_41 : B.gon 41 = 22) (gon_43 : B.gon 43 = 24) (fdia : F2DiaLink F)
    (frob2 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p,
      (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) → F.dia 2 y = y) :
    StabInputs B.X F R where
  P := B.P
  pic := B.pic
  picDia := B.picDia
  G := B.G
  geom := B.geom
  Q := B.Q
  quot := B.quot
  mazur := B.mazur
  RC := RC
  ratCusp := ratCusp
  RP := RP
  redPic := redPic
  IsStrange := B.IsStrange
  strange_even := B.strange_even
  strange_orders := B.strange_orders
  lem_finite_gen := B.lem_finite_gen
  J1_finite := B.J1_finite
  gon := B.gon
  gon_bound := B.gon_bound
  gon_37 := gon_37
  gon_41 := gon_41
  gon_43 := gon_43
  gon_47 := B.gon_47
  closed := B.closed
  fdia := fdia
  frob2 := frob2

variable {X : X1Model}

/-! ## `lem:finite` for `α = ∑ ⟨g_i⟩ - ∑ ⟨g'_i⟩` -/

/-- The element `∑_i [g_i]` of `ℤ[ℕ]`. -/
noncomputable def listElt (gs : List ℕ) : ℕ →₀ ℤ := (gs.map fun g => Finsupp.single g 1).sum

theorem act_listElt (P : X1Pic X) (p : ℕ) (gs : List ℕ) (c : P.Pic p) :
    P.act p (listElt gs) c = sumH P p gs c := by
  induction gs with
  | nil => simp [listElt, X1Pic.act, sumH]
  | cons g gs ih =>
    rw [sumH_apply] at ih ⊢
    simp only [listElt, List.map_cons, List.sum_cons] at ih ⊢
    rw [act_add, act_single, one_smul, ih]

theorem charEval_listElt {p : ℕ} (χ : DirichletCharacter ℂ p) (gs : List ℕ) :
    charEval χ (listElt gs) = (gs.map fun g => χ (g : ZMod p)).sum := by
  induction gs with
  | nil => simp [listElt, charEval]
  | cons g gs ih =>
    simp only [listElt, List.map_cons, List.sum_cons] at ih ⊢
    rw [charEval_add, charEval_single, ih]
    simp

theorem coeffSum_listElt (gs : List ℕ) : ((listElt gs).sum fun _ n => n) = gs.length := by
  induction gs with
  | nil => simp [listElt]
  | cons g gs ih =>
    simp only [listElt, List.map_cons, List.sum_cons] at ih ⊢
    rw [coeffSum_add, coeffSum_single, ih]
    simp; ring

theorem mem_support_listElt {gs : List ℕ} {a : ℕ} (h : a ∈ (listElt gs).support) : a ∈ gs := by
  induction gs with
  | nil => simp [listElt] at h
  | cons g gs ih =>
    simp only [listElt, List.map_cons, List.sum_cons] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h1
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h1)

/-- `lem:finite` (general form) for `α = ∑ ⟨g_i⟩ - ∑ ⟨g'_i⟩`: if `#gs = #gs'` (so `χ(α) = 0` for
the trivial character) and `∑ χ(g_i) = ∑ χ(g'_i)` for every strange `χ`, then `α J₁(p)(ℚ)` is
finite. -/
theorem alphaH_finite {P : X1Pic X} {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop}
    (hL : LemFiniteGen P IsStrange) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {gs gs' : List ℕ}
    (hlen : gs.length = gs'.length) (hgs : ∀ g ∈ gs, ¬ p ∣ g) (hgs' : ∀ g ∈ gs', ¬ p ∣ g)
    (hχ : ∀ χ, IsStrange p χ →
      (gs.map fun g => χ (g : ZMod p)).sum = (gs'.map fun g => χ (g : ZMod p)).sum) :
    (alphaH P p gs gs' '' P.J p).Finite := by
  have h := hL p hp h5 (listElt gs - listElt gs')
    (fun a ha => by
      rcases Finset.mem_union.mp (Finsupp.support_sub ha) with h1 | h1
      · exact hgs a (mem_support_listElt h1)
      · exact hgs' a (mem_support_listElt h1))
    (by rw [coeffSum_sub, coeffSum_listElt, coeffSum_listElt, hlen, sub_self])
    (fun χ hs => by rw [charEval_sub, charEval_listElt, charEval_listElt, hχ χ hs, sub_self])
  have heq : P.act p (listElt gs - listElt gs') = alphaH P p gs gs' := by
    funext c
    rw [act_sub, act_listElt, act_listElt]
    rfl
  rwa [heq] at h

/-- `(⟨a⟩ - 1) J₁(p)(ℚ)` from `alphaH [a] [1]`. -/
theorem diamondFinite_of_alphaH {P : X1Pic X} (hPD : X1PicDia P) {p a : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (h : (alphaH P p [a] [1] '' P.J p).Finite) : P.DiamondFinite p a := by
  have : ⇑(alphaH P p [a] [1]) = fun c => P.diaP p a c - c := by
    funext c
    simp [alphaH, sumH, hPD.diaP_one hp h5]
  unfold X1Pic.DiamondFinite
  rwa [this] at h

namespace StabInputs

variable {F : F2Model} {R : RedModel X F} (S : StabInputs X F R)

/-- There are no strange characters at `p < 10^5` if `p` is not in `[DSt, Table 2]`. -/
theorem not_strange (S : StabInputs X F R) {p : ℕ} (hp : p.Prime) (hlt : p < 10 ^ 5)
    (hnone : (strangeRaw.lookup p).getD [] = []) (χ : DirichletCharacter ℂ p) :
    ¬ S.IsStrange p χ := fun hχ => by
  have := (S.strange_orders p hp hlt (orderOf χ)).mp ⟨χ, hχ, rfl⟩
  rw [hnone] at this
  simp at this

/-- The order of a strange character at `p < 10^5` is in `[DSt, Table 2]`. -/
theorem strange_order (S : StabInputs X F R) {p : ℕ} (hp : p.Prime) (hlt : p < 10 ^ 5)
    {χ : DirichletCharacter ℂ p} (hχ : S.IsStrange p χ) :
    orderOf χ ∈ (strangeRaw.lookup p).getD [] :=
  (S.strange_orders p hp hlt (orderOf χ)).mp ⟨χ, hχ, rfl⟩

/-- `(⟨a⟩ - 1) J₁(p)(ℚ)` is finite if `p < 10^5` is not strange. -/
theorem diamondFinite_not_strange (S : StabInputs X F R) {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hlt : p < 10 ^ 5) (hnone : (strangeRaw.lookup p).getD [] = []) (ha : ¬ p ∣ a) :
    S.P.DiamondFinite p a :=
  diamondFinite_of_alphaH S.picDia hp h5
    (alphaH_finite S.lem_finite_gen hp h5 rfl (by simpa using ha)
      (by
        simp only [List.mem_singleton, forall_eq]
        exact fun h => absurd (Nat.le_of_dvd one_pos h) (by omega))
      (fun χ hχ => absurd hχ (S.not_strange hp hlt hnone χ)))

end StabInputs

/-! ## Helpers on `Z`, `C'` and the Stage 1 model -/

theorem Cprime_deg {F : F2Model} {R : RedModel X F} (hX : X1Link X) (hR : RedLink R) {d p : ℕ}
    (w : PointOfOrder d p) : F.divDeg (R.Cprime w) + F.divDeg (R.Zfull w) = d := by
  have h := RedModel.divDeg_Dbar hX hR w
  rw [R.Dbar_eq, F2Model.divDeg_add] at h
  omega

theorem Zfull_of_isOne {F : F2Model} {R : RedModel X F} {d p : ℕ} (w : PointOfOrder d p)
    {A : Set (NR F p)} (h : IsOne A (R.Zsub w)) : ∃ y ∈ A, R.Zfull w = {y.val} := by
  obtain ⟨y, hy, hZ⟩ := h
  refine ⟨y, hy, ?_⟩
  rw [← R.Zsub_val, hZ]; rfl

theorem Zfull_of_isPair {F : F2Model} {R : RedModel X F} {d p : ℕ} (w : PointOfOrder d p)
    {A B : Set (NR F p)} (h : IsPair A B (R.Zsub w)) :
    ∃ y ∈ A, ∃ z ∈ B, R.Zfull w = {y.val, z.val} := by
  obtain ⟨y, hy, z, hz, hZ⟩ := h
  refine ⟨y, hy, z, hz, ?_⟩
  rw [← R.Zsub_val, hZ]; rfl

theorem Zfull_eq_zero {F : F2Model} {R : RedModel X F} {d p : ℕ} (w : PointOfOrder d p)
    (h : R.Zsub w = 0) : R.Zfull w = 0 := by
  rw [← R.Zsub_val, h]; rfl

theorem kind_of_toKind_ss {k : FKind} (h : toKind k = Kind.supersingular) :
    k = FKind.supersingular := by
  cases k <;> simp_all [toKind]

theorem kind_of_toKind_nc {k : FKind} (h : toKind k = Kind.nonRationalCusp) (h' : k ≠ FKind.ratCusp) :
    k = FKind.nonRatCusp := by
  cases k <;> simp_all [toKind]

theorem toKind_ordinary {k : FKind} : toKind k = Kind.ordinary ↔ k = FKind.ordinary := by
  cases k <;> simp [toKind]

/-- If the multiset `Z` is fixed pointwise by `f`, then `Z.map f = Z`. -/
theorem map_eq_of_fix {α : Type*} {f : α → α} {Z : Multiset α} (h : ∀ y ∈ Z, f y = y) :
    Z.map f = Z := by
  conv_rhs => rw [← Multiset.map_id Z]
  exact Multiset.map_congr rfl h

/-- `⟨2^k⟩` fixes the points fixed by `⟨2⟩`. -/
theorem F2DiaLink.pow_fix {F : F2Model} (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {a : ℕ} (ha : ¬ p ∣ a) {y : F.Pt p} (hy : F.dia a y = y) : ∀ k, F.dia (a ^ k) y = y
  | 0 => by rw [pow_zero]; exact hF.dia_one hp h5 y
  | k + 1 => by
    rw [pow_succ, hF.dia_mul hp h5 _ _ y (fun h => ha (hp.dvd_of_dvd_pow h)) ha, hy,
      F2DiaLink.pow_fix hF hp h5 ha hy k]


end InputsSec

section CommonSec


open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-! ## Cuspidal and non-cuspidal parts -/

theorem actD_noncusp {RC : RatCusps X} {p : ℕ} (hRC : RatCuspLink RC R p) {gs : List ℕ}
    (hgs : ∀ g ∈ gs, ¬ p ∣ g) {D : Multiset (X.Cl p)} (hD : ∀ y ∈ D, ¬ X.IsCusp y) :
    ∀ y ∈ actD X gs D, ¬ X.IsCusp y := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro y hy
    rw [actD_cons, Multiset.mem_add] at hy
    rcases hy with hy | hy
    · obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hy
      exact hRC.dia_noncusp g y' (hgs g (List.mem_cons_self ..)) (hD y' hy')
    · exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) y hy

theorem actD_cusp {RC : RatCusps X} {p : ℕ} (hRC : RatCuspLink RC R p) {gs : List ℕ}
    (hgs : ∀ g ∈ gs, ¬ p ∣ g) {C : Multiset (X.Cl p)} (hC : ∀ c ∈ C, RC.IsRat c) :
    ∀ y ∈ actD X gs C, X.IsCusp y := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro y hy
    rw [actD_cons, Multiset.mem_add] at hy
    rcases hy with hy | hy
    · obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hy
      exact hRC.rat_cusp _ (hRC.rat_dia g y' (hgs g (List.mem_cons_self ..)) (hC y' hy'))
    · exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) y hy

/-- `A + C₁ = B + C₂` with `A`, `B` non-cuspidal and `C₁`, `C₂` cuspidal gives `A = B`. -/
theorem noncusp_eq {p : ℕ} {A B C₁ C₂ : Multiset (X.Cl p)} (hA : ∀ y ∈ A, ¬ X.IsCusp y)
    (hB : ∀ y ∈ B, ¬ X.IsCusp y) (hC₁ : ∀ y ∈ C₁, X.IsCusp y) (hC₂ : ∀ y ∈ C₂, X.IsCusp y)
    (h : A + C₁ = B + C₂) : A = B := by
  classical
  have h1 := congrArg (Multiset.filter fun y => ¬ X.IsCusp y) h
  simp only [Multiset.filter_add] at h1
  rwa [Multiset.filter_eq_self.mpr hA, Multiset.filter_eq_self.mpr hB,
    Multiset.filter_eq_nil.mpr (fun c hc h => h (hC₁ c hc)),
    Multiset.filter_eq_nil.mpr (fun c hc h => h (hC₂ c hc)), add_zero, add_zero] at h1

/-- A point of `⟨a⟩ D` for the trace divisor `D` is `⟨a⟩ x`, `x` the closed point of `w`. -/
theorem eq_of_mem_map_trace {d p a : ℕ} (w : PointOfOrder d p) {y : X.Cl p}
    (h : y ∈ (X.trace w).map (X.dia a)) : y = X.dia a (X.pt w) := by
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp h
  rw [X1Model.trace] at hy'
  rw [Multiset.eq_of_mem_replicate hy']

theorem pt_mem_trace (hX : X1Link X) {d p : ℕ} (w : PointOfOrder d p) : X.pt w ∈ X.trace w := by
  rw [X1Model.trace, Multiset.mem_replicate]
  exact ⟨(trace_mult_pos hX w).ne', rfl⟩

/-! ## `lem:stabgen` for trace divisors -/

/-- **`lem:stabgen` for the trace divisor** `D` of `w` and the rational cuspidal divisor `C`
lifting `C'`, for `α = ∑ ⟨g_i⟩ - ∑ ⟨g'_i⟩` with `α J₁(p)(ℚ)` finite: if `α Z = 0` as a divisor
(`∑ g_i Z = ∑ g'_i Z`) and `k (d + c) < gon`, then `∑ g_i D = ∑ g'_i D` (by the remark after
`lem:stabgen`: `D` has no cusps, `C` is cuspidal and `Δ(p)` preserves the cusps). -/
theorem stabgen_trace (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) {gs gs' : List ℕ} (hlen : gs.length = gs'.length)
    (hgs : ∀ g ∈ gs, ¬ p ∣ g) (hgs' : ∀ g ∈ gs', ¬ p ∣ g)
    (hfin : (alphaH S.P p gs gs' '' S.P.J p).Finite) {d : ℕ} (w : PointOfOrder d p)
    (hZ : (gs.map fun g => (R.Zfull w).map (F.dia g)).sum =
      (gs'.map fun g => (R.Zfull w).map (F.dia g)).sum)
    (hgon : gs.length * (d + F.divDeg (R.Cprime w)) < S.gon p) :
    actD X gs (X.trace w) = actD X gs' (X.trace w) := by
  have hRC := S.ratCusp p hp h5
  have hRa := RedLink.toAt hR p
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun y hy => (Multiset.mem_filter.mp hy).2)
  have hCdeg : X.divDeg C = F.divDeg (R.Cprime w) := by
    rw [← divDeg_bind_red hRa C, hCred]
  have key := stabgen S.pic S.geom (S.redPic p hp h5) S.closed hp h5 hlen hgs hgs' hfin
    (X.trace w) C ?kill ?gon
  case kill =>
    congr 1
    rw [Multiset.add_bind, Multiset.add_bind, bind_actD hRa hgs, bind_actD hRa hgs',
      bind_actD hRa hgs, bind_actD hRa hgs', hCred]
    change (gs.map fun g => (R.Dbar w).map (F.dia g)).sum +
        (gs'.map fun g => (R.Cprime w).map (F.dia g)).sum =
      (gs'.map fun g => (R.Dbar w).map (F.dia g)).sum +
        (gs.map fun g => (R.Cprime w).map (F.dia g)).sum
    simp only [R.Dbar_eq, Multiset.map_add, List.sum_map_add, hZ]
    abel
  case gon => rw [hX.trace_deg w, hCdeg]; exact hgon
  exact noncusp_eq (actD_noncusp hRC hgs (hX.trace_not_cusp w))
    (actD_noncusp hRC hgs' (hX.trace_not_cusp w)) (actD_cusp hRC hgs' hCrat)
    (actD_cusp hRC hgs hCrat) key

/-! ## Arithmetic -/

/-- `IsDiamondOrder p a k` means `k = ord(⟨a⟩)`. -/
theorem isDiamondOrder_eq {p a k : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (h : IsDiamondOrder p a k) :
    k = ordDelta p a := by
  obtain ⟨hk, hpm, hmin⟩ := h
  obtain ⟨hpos, hspec⟩ := ordDelta_spec hp ha
  have h1 : ordDelta p a ∣ k := (hspec k).mp hpm
  have h2 : a ^ ordDelta p a % p = 1 ∨ a ^ ordDelta p a % p = p - 1 := (hspec _).mpr dvd_rfl
  by_contra hne
  have hlt : ordDelta p a < k := lt_of_le_of_ne (Nat.le_of_dvd hk h1) (Ne.symm hne)
  have := hmin _ hlt hpos
  rcases h2 with h2 | h2
  · exact this.1 h2
  · exact this.2 h2

theorem not_dvd_of_lt {p a : ℕ} (h0 : 0 < a) (h : a < p) : ¬ p ∣ a :=
  fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)


theorem zmod97_8 : (8 : ZMod 97) = ((5 : ℕ) : ZMod 97) ^ 6 := by decide

theorem zmod97_16 : ((16 : ℕ) : ZMod 97) = ((2 : ℕ) : ZMod 97) * (8 : ZMod 97) := by decide

/-- The strange characters modulo `97` (of order `12`) take the value `-1` at `8 = 5^6`
(`5` generates `Δ(97)`). -/
theorem strange97_eight (S : StabInputs X F R) {χ : DirichletCharacter ℂ 97}
    (hχ : S.IsStrange 97 χ) : χ (8 : ZMod 97) = -1 := by
  have : Fact (97 : ℕ).Prime := ⟨by norm_num⟩
  have hord : orderOf χ = 2 * 6 := by
    have h1 := S.strange_order (by norm_num) (by norm_num) hχ
    have hl : (strangeRaw.lookup 97).getD [] = [12] := by decide
    rw [hl] at h1; simpa using h1
  have hgen := gen_surj_check (12, 97, 4, 3, 5, 6) (by simp [subcoverData])
  have h := pow_e_eq_neg_one (p := 97) (g := 5) (e := 6) (by norm_num) hgen
    (S.strange_even 97 χ hχ) hord (by norm_num)
  rw [zmod97_8, map_pow, h]


/-- `lem:stab` for `hZ = Z` with `deg Z = k`: `ord(h) ∣ c = d - k`. -/
theorem stab_Z (S : StabInputs X F R) (hX : X1Link X) (hR : RedLink R) {p a : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a) (hfin : S.P.DiamondFinite p a) {d k : ℕ}
    (w : PointOfOrder d p) (hfix : (R.Zfull w).map (F.dia a) = R.Zfull w)
    (hk : F.divDeg (R.Zfull w) = k) (hgon : d + (d - k) < S.gon p) : ordDelta p a ∣ d - k := by
  have hc : F.divDeg (R.Cprime w) = d - k := by
    have h1 := Cprime_deg hX hR w
    omega
  have key := stab_dvd_c S.pic S.picDia S.geom hX (RedLink.toAt hR p) (S.ratCusp p hp h5)
    (S.redPic p hp h5) S.closed hp h5 ha hfin w hfix (by rw [hc]; exact hgon)
  rwa [hc] at key

theorem divDeg_pair {p : ℕ} (y z : F.Pt p) : F.divDeg ({y, z} : Multiset (F.Pt p)) =
    F.deg y + F.deg z := by
  simp [F2Model.divDeg]

theorem divDeg_one {p : ℕ} (y : F.Pt p) : F.divDeg ({y} : Multiset (F.Pt p)) = F.deg y := by
  simp [F2Model.divDeg]


end CommonSec

end Paper57.Stage2.Stab
