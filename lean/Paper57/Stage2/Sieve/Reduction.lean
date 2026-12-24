import Paper57.Stage2.Sieve.Divisors
import Paper57.Local

/-!
# Paper 57, Stage 2, track A: reduction modulo `2` of the trace divisor, and the real `Z`

Paper: `sections/02_notation.tex`, `\label{sec:trace}`: for a trace divisor `D` (of a point of
order `p` over a number field of degree `d`), `D̄ = Z + C'`, where `C'` is supported on the
`𝔽₂`-rational cusps of `X₁(p)_{𝔽₂}` and `Z` has none of them in its support (`Z` may contain
non-rational cusps).

* `RedModel X F`: the specialisation of closed points `red x` (the reduction modulo `2` of the
  closed point `x` of `X₁(p)` over `ℚ`, an effective divisor on `X₁(p)_{𝔽₂}`, as a multiset of
  closed points).
* `RedLink`: its (M) properties: degree is preserved, and `red` commutes with the diamond operators.
* `Dbar w` (*defined*): the reduction of the trace divisor `X.trace w`, i.e. `red` applied to the
  trace divisor (`Multiset.bind`); `Cprime w`, `Zfull w` (*defined*): its parts on and off the
  `𝔽₂`-rational cusps, so `Dbar w = Zfull w + Cprime w` (`Dbar_eq`), with the multiplicity
  `d / [ℚ(x) : ℚ]` retained (`Zfull_eq_nsmul`), degree `≤ d` (`Zfull_deg_le`) and the non-rational
  cusps retained.
* `toLocalModel X F R E`: the Stage 1 `LocalModel` whose points are the closed points of
  `X₁(p)_{𝔽₂}` other than the `𝔽₂`-rational cusps (`NR F p`), with kind and degree from `F`, and
  whose `Z` is `Zsub w`, the multiset `Zfull w` viewed in `NR F p` (`Zsub_val`). So every Stage 1
  field stated with this model (`prop_cusps`, `prop_53`, `hecke_sieve`, ...) is a statement about
  the real reduction of the trace divisor. The exceptional sets of Table 7 are supplied as sets of
  closed points of `X₁(p)_{𝔽₂}` (`ExcSets`).
* `localCensus_deg_le`: the field `deg_le` of Stage 1's `LocalCensus` holds for this model (proved
  from `X1Link` and `RedLink`).
-/

namespace Paper57.Stage2.Sieve

open Paper57

/-- The specialisation (reduction modulo `2`) of the closed points of `X₁(p)` over `ℚ`. -/
structure RedModel (X : X1Model) (F : F2Model) : Type where
  /-- the reduction of the closed point `x` of `X₁(p)` over `ℚ`: an effective divisor of degree
  `[ℚ(x) : ℚ]` on `X₁(p)_{𝔽₂}` (the closure of `x` in the smooth model over `ℤ_{(2)}`, intersected
  with the special fibre) -/
  red : {p : ℕ} → X.Cl p → Multiset (F.Pt p)

/-- The (M) facts about the specialisation of closed points (properties of the smooth proper model
of `X₁(p)` over `ℤ[1/p]`, `sections/02_notation.tex`). -/
structure RedLink {X : X1Model} {F : F2Model} (R : RedModel X F) : Prop where
  /-- (M) specialisation preserves degree: `deg red x = [ℚ(x) : ℚ]` (the closure of `x` is finite
  and flat over `ℤ_{(2)}` of degree `[ℚ(x) : ℚ]`) -/
  red_deg : ∀ {p : ℕ} (x : X.Cl p), F.divDeg (R.red x) = X.deg x
  /-- (M) specialisation commutes with the diamond operators (they extend to automorphisms of the
  smooth model) -/
  red_dia : ∀ {p : ℕ} (a : ℕ) (x : X.Cl p), R.red (X.dia a x) = (R.red x).map (F.dia a)

/-- The closed points of `X₁(p)_{𝔽₂}` other than the `𝔽₂`-rational cusps. -/
abbrev NR (F : F2Model) (p : ℕ) : Type := {y : F.Pt p // F.kind y ≠ FKind.ratCusp}

/-- The Stage 1 kind of a closed point which is not an `𝔽₂`-rational cusp. The value at `ratCusp`
is a junk value (`nonRationalCusp`), never used: `NR` excludes these points. -/
def toKind : FKind → Kind
  | .ordinary => .ordinary
  | .supersingular => .supersingular
  | .ratCusp => .nonRationalCusp
  | .nonRatCusp => .nonRationalCusp

/-- The exceptional sets of ordinary closed points of Table 7 (Section 6), as sets of closed points
of `X₁(p)_{𝔽₂}`; see the docstring of Stage 1's `LocalModel` for their descriptions. -/
structure ExcSets (F : F2Model) : Type where
  O6_37 : Set (F.Pt 37)
  O9_37 : Set (F.Pt 37)
  O10a_37 : Set (F.Pt 37)
  O10b_37 : Set (F.Pt 37)
  O14_41 : Set (F.Pt 41)
  O12_43 : Set (F.Pt 43)
  O14_43 : Set (F.Pt 43)
  O15_43 : Set (F.Pt 43)
  O20_61 : Set (F.Pt 61)
  O8_113 : Set (F.Pt 113)

lemma bind_replicate {α β : Type*} (n : ℕ) (x : α) (f : α → Multiset β) :
    (Multiset.replicate n x).bind f = n • f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]

namespace RedModel

variable {X : X1Model} {F : F2Model} (R : RedModel X F)

/-- The reduction `D̄` of the trace divisor of a witness: `red` applied to `X.trace w`. -/
def Dbar {d p : ℕ} (w : PointOfOrder d p) : Multiset (F.Pt p) := (X.trace w).bind R.red

/-- `C'`: the part of `D̄` on the `𝔽₂`-rational cusps. -/
def Cprime {d p : ℕ} (w : PointOfOrder d p) : Multiset (F.Pt p) :=
  (R.Dbar w).filter fun y => F.kind y = FKind.ratCusp

/-- `Z`: the part of `D̄` off the `𝔽₂`-rational cusps (non-rational cusps are kept). -/
def Zfull {d p : ℕ} (w : PointOfOrder d p) : Multiset (F.Pt p) :=
  (R.Dbar w).filter fun y => F.kind y ≠ FKind.ratCusp

/-- The partial map to `NR F p`. -/
def toNR {p : ℕ} (y : F.Pt p) : Option (NR F p) :=
  if h : F.kind y = FKind.ratCusp then none else some ⟨y, h⟩

/-- `Z` as a multiset of closed points of `NR F p` (the type of points of Stage 1's model). -/
def Zsub {d p : ℕ} (w : PointOfOrder d p) : Multiset (NR F p) := (R.Dbar w).filterMap toNR

/-- `D̄ = Z + C'`. -/
theorem Dbar_eq {d p : ℕ} (w : PointOfOrder d p) : R.Dbar w = R.Zfull w + R.Cprime w := by
  unfold Zfull Cprime
  rw [add_comm]
  exact (Multiset.filter_add_not _ _).symm

lemma filterMap_toNR_val {p : ℕ} (S : Multiset (F.Pt p)) :
    (S.filterMap toNR).map Subtype.val = S.filter fun y => F.kind y ≠ FKind.ratCusp := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons y S ih =>
    by_cases h : F.kind y = FKind.ratCusp
    · rw [Multiset.filterMap_cons_none _ _ (by simp [toNR, h]),
        Multiset.filter_cons_of_neg _ (by simpa using h), ih]
    · rw [Multiset.filterMap_cons_some (b := ⟨y, h⟩) _ _ _ (by simp [toNR, h]),
        Multiset.map_cons, Multiset.filter_cons_of_pos (p := fun y => F.kind y ≠ FKind.ratCusp) _ h,
        ih]

/-- `Zsub w` is `Zfull w`. -/
theorem Zsub_val {d p : ℕ} (w : PointOfOrder d p) : (R.Zsub w).map Subtype.val = R.Zfull w :=
  filterMap_toNR_val _

/-- The multiplicity: `D̄ = (d / [ℚ(x) : ℚ]) · red x` and so `Z = (d / [ℚ(x) : ℚ]) · Z₀` with `Z₀`
the part of `red x` off the `𝔽₂`-rational cusps, `x = pt w`. -/
theorem Zfull_eq_nsmul {d p : ℕ} (w : PointOfOrder d p) :
    R.Zfull w = (d / X.deg (X.pt w)) •
      (R.red (X.pt w)).filter fun y => F.kind y ≠ FKind.ratCusp := by
  unfold Zfull Dbar X1Model.trace
  rw [bind_replicate, Multiset.filter_nsmul]

variable {R}

theorem divDeg_Dbar (hX : X1Link X) (hR : RedLink R) {d p : ℕ} (w : PointOfOrder d p) :
    F.divDeg (R.Dbar w) = d := by
  have h := hX.trace_deg w
  unfold Dbar
  unfold X1Model.divDeg at h
  unfold F2Model.divDeg
  rw [Multiset.map_bind, Multiset.sum_bind]
  have : (X.trace w).map (fun a => ((R.red a).map F.deg).sum) = (X.trace w).map X.deg :=
    Multiset.map_congr rfl fun x _ => hR.red_deg x
  rw [this]
  exact h

/-- `deg Z ≤ d`. -/
theorem Zfull_deg_le (hX : X1Link X) (hR : RedLink R) {d p : ℕ} (w : PointOfOrder d p) :
    F.divDeg (R.Zfull w) ≤ d := by
  have h := divDeg_Dbar hX hR w
  rw [R.Dbar_eq, F2Model.divDeg_add] at h
  omega

/-- If `Z = {y}`, then `Zsub = {y}`. -/
theorem Zsub_singleton {d p : ℕ} (w : PointOfOrder d p) {y : F.Pt p} (h : R.Zfull w = {y}) :
    ∃ x : NR F p, x.val = y ∧ R.Zsub w = {x} := by
  have hval := R.Zsub_val w
  rw [h] at hval
  obtain ⟨a, ha, hay⟩ := Multiset.map_eq_singleton.1 hval
  exact ⟨a, hay, ha⟩

/-- If `Z = {y₁, y₂}`, then `Zsub = {y₁, y₂}`. -/
theorem Zsub_pair {d p : ℕ} (w : PointOfOrder d p) {y₁ y₂ : F.Pt p}
    (h : R.Zfull w = {y₁, y₂}) :
    ∃ x₁ x₂ : NR F p, x₁.val = y₁ ∧ x₂.val = y₂ ∧ R.Zsub w = {x₁, x₂} := by
  have hval := R.Zsub_val w
  rw [h] at hval
  have hc : Multiset.card (R.Zsub w) = 2 := by
    have := congrArg Multiset.card hval
    rw [Multiset.card_map] at this
    rw [this]; rfl
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 hc
  rw [hab] at hval
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hval
  rcases Multiset.cons_eq_cons.1 hval with ⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩
  · exact ⟨a, b, h1, Multiset.singleton_inj.1 h2, hab⟩
  · have hcs : cs = 0 := by
      have := congrArg Multiset.card h1
      simp at this
      exact this
    subst hcs
    have hb : b.val = y₁ := Multiset.singleton_inj.1 h1
    have ha : a.val = y₂ := (Multiset.singleton_inj.1 h2).symm
    exact ⟨b, a, hb, ha, by rw [hab, Multiset.pair_comm]⟩

/-- If `Z = 0`, then `Zsub = 0`. -/
theorem Zsub_zero {d p : ℕ} (w : PointOfOrder d p) (h : R.Zfull w = 0) : R.Zsub w = 0 := by
  have hval := R.Zsub_val w
  rw [h] at hval
  exact Multiset.map_eq_zero.1 hval

/-- No `𝔽₂`-rational cusp is in the support of `Z`. -/
theorem Zfull_not_ratCusp {d p : ℕ} (w : PointOfOrder d p) :
    ∀ y ∈ R.Zfull w, F.kind y ≠ FKind.ratCusp := fun _ hy => (Multiset.mem_filter.1 hy).2

end RedModel

/-- The Stage 1 local model built from the real objects: points `NR F p`, kind and degree from
`F`, and `Z := Zsub`, the part of the reduction of the trace divisor off the `𝔽₂`-rational cusps.
-/
def toLocalModel (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : LocalModel where
  Pt := NR F
  kind := fun y => toKind (F.kind y.val)
  deg := fun y => F.deg y.val
  Z := fun w => R.Zsub w
  O6_37 := {y | y.val ∈ E.O6_37}
  O9_37 := {y | y.val ∈ E.O9_37}
  O10a_37 := {y | y.val ∈ E.O10a_37}
  O10b_37 := {y | y.val ∈ E.O10b_37}
  O14_41 := {y | y.val ∈ E.O14_41}
  O12_43 := {y | y.val ∈ E.O12_43}
  O14_43 := {y | y.val ∈ E.O14_43}
  O15_43 := {y | y.val ∈ E.O15_43}
  O20_61 := {y | y.val ∈ E.O20_61}
  O8_113 := {y | y.val ∈ E.O8_113}

/-- The field `deg_le` of Stage 1's `LocalCensus` (`deg Z ≤ d`) holds for `toLocalModel`. -/
theorem localCensus_deg_le {X : X1Model} {F : F2Model} {R : RedModel X F} (E : ExcSets F)
    (hX : X1Link X) (hR : RedLink R) {d p : ℕ} (w : PointOfOrder d p) :
    (((toLocalModel X F R E).Z w).map (toLocalModel X F R E).deg).sum ≤ d := by
  have h := RedModel.Zfull_deg_le hX hR w
  rw [← R.Zsub_val] at h
  unfold F2Model.divDeg at h
  rw [Multiset.map_map] at h
  exact h

end Paper57.Stage2.Sieve
