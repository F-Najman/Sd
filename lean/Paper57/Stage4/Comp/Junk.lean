import Paper57.Stage3.Unify.Census

/-!
# Paper 57, Stage 4, track M: the unguarded fields `dia_mod`, `A_dia`, `red_dia`, `red_deg` are junk conventions

The endpoint has four (M) fields that are stated outside the paper's range (`CHECKPOINT-STAGE3.md` task 3,
review A should-fixes 1 and 3):

* `Stab.F2DiaLink.dia_mod`: `⟨a⟩ = ⟨a mod p⟩` on `X₁(p)_{𝔽₂}` for **all** `a` (also `p ∣ a`, where the paper
  defines no `⟨a⟩`);
* `Unify.F2Equiv.A_dia`: `A_q ⟨a⟩ = ⟨a⟩ A_q` for **all** `q` (the paper defines `A_q` only for odd primes `q ≠ p`);
* `Sieve.RedLink.red_dia`, `red_deg`: specialisation commutes with `⟨a⟩` and preserves degrees at **all** `p` and
  `a` (the paper uses primes `p ≥ 5` and `p ∤ a`).

Their consumers in Stages 2 and 3 take the whole structures, so a guarded Stage 4 field cannot be passed to them
without re-proving those modules. Instead we show here that each unguarded field adds no mathematical content:
from the **guarded** version (stated below: `F2DiaLinkG`, `F2EquivG`, `RedLinkG`) on any data, we construct data
that agree with the original on the paper's range and satisfy the **unguarded** Stage 2/3 structure.

* `junkF F` (`⟨a⟩ := id` when `p ∣ a`, `p` a prime `≥ 5`), `junkH H` (`A_q := 0` unless `q` is an odd prime
  `≠ p`): `F2DiaLinkG.junk`, `F2EquivG.junk` give `F2DiaLink (junkF F)` and `F2Equiv (junkF F) (junkH H)`;
  `junkF_dia`, `junkH_A`, `junkH_Principal`: they agree with `F`, `H` for `p ∤ a` resp. odd primes `q ≠ p` (the
  types `Pt`, `kind`, `deg`, `Div` are unchanged by `rfl`).
* `junkX X`, `junkFR X F`, `junkR R`: for the reduction, also the closed points of `X₁(p)_{𝔽₂}` at the
  non-paper levels `p` (not a prime `≥ 5`) are enlarged by a copy of `X₁(p)`'s closed points (an empty type at the
  paper's levels), and `R` sends them there. `RedLinkG.junk` gives `RedLink (junkR R)` and `F2DiaLink (junkFR X F)`;
  `junkFR_inl_*`, `junkR_red_good`, `junkFR_surj`: at every prime `p ≥ 5` the old points embed bijectively,
  preserving kind, degree, `⟨a⟩` (`p ∤ a`) and the reduction.

So, for an intended model satisfying the guarded statements (which is what the paper asserts), the unguarded
fields can be met by changing the data only outside the paper's range. Whether *every other* field of the
endpoint still holds for the modified data is a statement about the other fields: it holds when they mention
`⟨a⟩`, `A_q` and the reduction only for primes `p ≥ 5`, `p ∤ a`, odd primes `q ≠ p`. The use sites were checked
by `scripts/stage4/M/uses.py` (log `logs/stage4/M/uses.log`; summary in `notes/stage4/M.md`).
-/

namespace Paper57.Stage4.Comp

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab
  Paper57.Stage3.Unify

open Classical

/-! ## The guarded versions -/

/-- `F2DiaLink` with `dia_mod` guarded by `p ∤ a` (the paper's range). -/
structure F2DiaLinkG (F : F2Model) : Prop where
  /-- (M) as `F2DiaLink.dia_one` -/
  dia_one : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, F.dia 1 y = y
  /-- (M) as `F2DiaLink.dia_mul` -/
  dia_mul : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (y : F.Pt p), ¬ p ∣ a → ¬ p ∣ b →
    F.dia (a * b) y = F.dia a (F.dia b y)
  /-- (M) for `p ∤ a`, `⟨a⟩` depends only on `a mod p` -/
  dia_mod : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (y : F.Pt p), ¬ p ∣ a → F.dia a y = F.dia (a % p) y

theorem F2DiaLink.toG {F : F2Model} (h : F2DiaLink F) : F2DiaLinkG F :=
  ⟨h.dia_one, h.dia_mul, fun hp h5 a y _ => h.dia_mod hp h5 a y⟩

/-- `F2Equiv` with `A_dia` guarded: `q` an odd prime `≠ p` (where `H.A q` is the reduction of `A_q`,
`HeckeNewCore.A_def`). -/
structure F2EquivG (F : F2Model) (H : HeckeF2 F) : Prop where
  /-- (M) as `F2Equiv.deg_dia` -/
  deg_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ y : F.Pt p, F.deg (F.dia a y) = F.deg y
  /-- (M) as `F2Equiv.kind_dia` -/
  kind_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ y : F.Pt p,
    F.kind (F.dia a y) = F.kind y
  /-- (M) as `F2Equiv.dia_neg` -/
  dia_neg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, F.dia (p - 1) y = y
  /-- (M) `A_q ⟨a⟩ = ⟨a⟩ A_q` on divisors, for odd primes `q ≠ p` -/
  A_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p →
    ∀ B : F.Div p, H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M) as `F2Equiv.principal_dia` -/
  principal_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ B : F.Div p,
    H.Principal (F.tr (F.dia a) B) ↔ H.Principal B

theorem F2Equiv.toG {F : F2Model} {H : HeckeF2 F} (h : F2Equiv F H) : F2EquivG F H :=
  ⟨h.deg_dia, h.kind_dia, h.dia_neg, fun hp h5 a ha q _ _ _ B => h.A_dia hp h5 a ha q B,
    h.principal_dia⟩

/-- `RedLink` guarded: at every prime `p ≥ 5`, Stage 2's `RedLinkAt` (with `p ∤ a` in `red_dia`). -/
def RedLinkG {X : X1Model} {F : F2Model} (R : RedModel X F) : Prop :=
  ∀ p, p.Prime → 5 ≤ p → RedLinkAt R p

theorem RedLink.toG {X : X1Model} {F : F2Model} {R : RedModel X F} (h : RedLink R) : RedLinkG R :=
  fun p _ _ => RedLink.toAt h p

/-! ## The junk convention for `⟨a⟩` and `A_q` -/

/-- `p ∣ a` at a prime `p ≥ 5` (where the paper defines no `⟨a⟩`). -/
def BadDia (p a : ℕ) : Prop := p.Prime ∧ 5 ≤ p ∧ p ∣ a

theorem not_badDia {p a : ℕ} (h : ¬ p ∣ a) : ¬ BadDia p a := fun hb => h hb.2.2

/-- `F` with the convention `⟨a⟩ := id` for `p ∣ a` (`p` a prime `≥ 5`). -/
noncomputable def junkF (F : F2Model) : F2Model where
  Pt := F.Pt
  kind := F.kind
  deg := F.deg
  dia := fun {p} a y => if BadDia p a then y else F.dia a y

/-- `junkF F` agrees with `F` on `⟨a⟩`, `p ∤ a`. -/
theorem junkF_dia {F : F2Model} {p a : ℕ} (h : ¬ p ∣ a) (y : F.Pt p) :
    (junkF F).dia a y = F.dia a y := if_neg (not_badDia h)

theorem junkF_dia_fun {F : F2Model} {p a : ℕ} (h : ¬ p ∣ a) :
    ((junkF F).dia a : F.Pt p → F.Pt p) = F.dia a := funext fun y => junkF_dia (F := F) h y

/-- `H` with the convention `A_q := 0` unless `q` is an odd prime `≠ p` (where `H.A q` is the reduction of `A_q`),
over `junkF F` (same points and divisors). -/
noncomputable def junkH {F : F2Model} (H : HeckeF2 F) : HeckeF2 (junkF F) where
  A := fun {p} q => if q.Prime ∧ q ≠ 2 ∧ q ≠ p then H.A q else 0
  Principal := fun {p} B => H.Principal (p := p) B

theorem junkH_A {F : F2Model} (H : HeckeF2 F) {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    ((junkH H).A (p := p) q : F.Div p →+ F.Div p) = H.A q := if_pos ⟨hq, hq2, hqp⟩

theorem junkH_Principal {F : F2Model} (H : HeckeF2 F) {p : ℕ} (B : F.Div p) :
    (junkH H).Principal B ↔ H.Principal B := Iff.rfl

/-- **The unguarded `F2DiaLink` from the guarded one**, for `junkF F`. -/
theorem F2DiaLinkG.junk {F : F2Model} (h : F2DiaLinkG F) : F2DiaLink (junkF F) where
  dia_one := by
    intro p hp h5 y
    have h1 : ¬ p ∣ 1 := fun hd => hp.one_lt.ne' (Nat.dvd_one.mp hd)
    exact (junkF_dia (F := F) h1 y).trans (h.dia_one hp h5 y)
  dia_mul := by
    intro p hp h5 a b y ha hb
    have hab : ¬ p ∣ a * b := fun hd => (hp.dvd_mul.mp hd).elim ha hb
    refine (junkF_dia (F := F) hab y).trans ?_
    refine (h.dia_mul hp h5 a b y ha hb).trans ?_
    rw [junkF_dia (F := F) hb y, junkF_dia (F := F) ha]
  dia_mod := by
    intro p hp h5 a y
    by_cases hpa : p ∣ a
    · have h0 : a % p = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff dvd_rfl).mpr hpa)
        (Nat.mod_lt _ hp.pos)
      have hb1 : BadDia p a := ⟨hp, h5, hpa⟩
      have hb2 : BadDia p (a % p) := ⟨hp, h5, h0 ▸ dvd_zero p⟩
      change (if BadDia p a then y else F.dia a y) = (if BadDia p (a % p) then y else F.dia (a % p) y)
      exact (if_pos hb1).trans (if_pos hb2).symm
    · have hpa' : ¬ p ∣ a % p := fun hd => hpa ((Nat.dvd_mod_iff dvd_rfl).mp hd)
      exact (junkF_dia (F := F) hpa y).trans ((h.dia_mod hp h5 a y hpa).trans
        (junkF_dia (F := F) hpa' y).symm)

/-- **The unguarded `F2Equiv` from the guarded one**, for `junkF F` and `junkH H`. -/
theorem F2EquivG.junk {F : F2Model} {H : HeckeF2 F} (h : F2EquivG F H) : F2Equiv (junkF F) (junkH H) where
  deg_dia := by
    intro p hp h5 a ha y
    exact (congrArg F.deg (junkF_dia (F := F) ha y)).trans (h.deg_dia hp h5 a ha y)
  kind_dia := by
    intro p hp h5 a ha y
    exact (congrArg F.kind (junkF_dia (F := F) ha y)).trans (h.kind_dia hp h5 a ha y)
  dia_neg := by
    intro p hp h5 y
    have hnd : ¬ p ∣ p - 1 := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    exact (junkF_dia (F := F) hnd y).trans (h.dia_neg hp h5 y)
  A_dia := by
    intro p hp h5 a ha q B
    change ((junkH H).A (p := p) q) (F.tr ((junkF F).dia a) B) = F.tr ((junkF F).dia a) ((junkH H).A q B)
    rw [junkF_dia_fun ha]
    by_cases hq : q.Prime ∧ q ≠ 2 ∧ q ≠ p
    · rw [junkH_A H hq.1 hq.2.1 hq.2.2]; exact h.A_dia hp h5 a ha q hq.1 hq.2.1 hq.2.2 B
    · change (if q.Prime ∧ q ≠ 2 ∧ q ≠ p then H.A q else 0) _ =
        F.tr (F.dia a) ((if q.Prime ∧ q ≠ 2 ∧ q ≠ p then H.A q else 0) B)
      rw [if_neg hq]
      show (0 : F.Div p) = F.tr (F.dia a) 0
      exact (map_zero _).symm
  principal_dia hp h5 a ha B := by
    change H.Principal (F.tr ((junkF F).dia a) B) ↔ H.Principal B
    rw [junkF_dia_fun ha]; exact h.principal_dia hp h5 a ha B

/-! ## The junk convention for the reduction -/

/-- A paper level: a prime `p ≥ 5`. -/
def Good (p : ℕ) : Prop := p.Prime ∧ 5 ≤ p

/-- The extra closed points at a non-paper level `p`: a copy of `X₁(p)`'s closed points (empty if `p` is a
prime `≥ 5`). -/
def JX (X : X1Model) (p : ℕ) : Type := {x : X.Cl p // ¬ Good p}

/-- `X` with the convention `⟨a⟩ := id` for `p ∣ a` (`p` a prime `≥ 5`). -/
noncomputable def junkX (X : X1Model) : X1Model where
  Cl := X.Cl
  deg := X.deg
  IsCusp := X.IsCusp
  dia := fun {p} a x => if BadDia p a then x else X.dia a x
  pt := X.pt

theorem junkX_dia {X : X1Model} {p a : ℕ} (h : ¬ p ∣ a) (x : X.Cl p) :
    (junkX X).dia a x = X.dia a x := if_neg (not_badDia h)

/-- `F` with the convention `⟨a⟩ := id` for `p ∣ a` and, at the non-paper levels, the extra points `JX X p`
(kind `ordinary`, the degree and `⟨a⟩` of `X`). -/
noncomputable def junkFR (X : X1Model) (F : F2Model) : F2Model where
  Pt := fun p => F.Pt p ⊕ JX X p
  kind := fun {_} y => Sum.elim F.kind (fun _ => FKind.ordinary) y
  deg := fun {_} y => Sum.elim F.deg (fun x => X.deg x.1) y
  dia := fun {p} a y => Sum.elim (fun y => Sum.inl ((junkF F).dia a y))
    (fun x => Sum.inr ⟨(junkX X).dia a x.1, x.2⟩) y

/-- The reduction for `junkFR X F`: the old reduction at the paper levels, `x ↦ x` at the others. -/
noncomputable def junkR {X : X1Model} {F : F2Model} (R : RedModel X F) : RedModel (junkX X) (junkFR X F) where
  red := fun {p} x => if h : Good p then (R.red x).map Sum.inl else {Sum.inr ⟨x, h⟩}

/-! ### Agreement at the paper levels -/

theorem junkFR_inl_kind {X : X1Model} {F : F2Model} {p : ℕ} (y : F.Pt p) :
    (junkFR X F).kind (Sum.inl y : (junkFR X F).Pt p) = F.kind y := rfl

theorem junkFR_inl_deg {X : X1Model} {F : F2Model} {p : ℕ} (y : F.Pt p) :
    (junkFR X F).deg (Sum.inl y : (junkFR X F).Pt p) = F.deg y := rfl

theorem junkFR_inl_dia {X : X1Model} {F : F2Model} {p a : ℕ} (h : ¬ p ∣ a) (y : F.Pt p) :
    (junkFR X F).dia a (Sum.inl y : (junkFR X F).Pt p) = Sum.inl (F.dia a y) := by
  exact congrArg Sum.inl (junkF_dia (F := F) h y)

/-- At a paper level every point of `junkFR X F` is an old point. -/
theorem junkFR_surj {X : X1Model} {F : F2Model} {p : ℕ} (hp : Good p) (z : (junkFR X F).Pt p) :
    ∃ y : F.Pt p, z = Sum.inl y := by
  rcases z with y | x
  · exact ⟨y, rfl⟩
  · exact absurd hp x.2

theorem junkR_red_good {X : X1Model} {F : F2Model} (R : RedModel X F) {p : ℕ} (hp : Good p) (x : X.Cl p) :
    (junkR R).red x = (R.red x).map Sum.inl := dif_pos hp

/-! ### The unguarded `RedLink` -/

/-- **The unguarded `RedLink` from the guarded one**, for `junkR R`; with the unguarded `F2DiaLink` for
`junkFR X F` from the guarded one. -/
theorem RedLinkG.junk {X : X1Model} {F : F2Model} {R : RedModel X F} (h : RedLinkG R) :
    RedLink (junkR R) where
  red_deg := by
    intro p
    show ∀ x : X.Cl p, (junkFR X F).divDeg ((junkR R).red x) = X.deg x
    intro x
    change ((if h : Good p then (R.red x).map Sum.inl else {Sum.inr ⟨x, h⟩}).map
      (junkFR X F).deg).sum = X.deg x
    by_cases hp : Good p
    · rw [dif_pos hp]
      exact (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans ((h p hp.1 hp.2).red_deg x)
    · rw [dif_neg hp]; rfl
  red_dia := by
    intro p a
    show ∀ x : X.Cl p, (junkR R).red ((junkX X).dia a x) = ((junkR R).red x).map ((junkFR X F).dia a)
    intro x
    change (if h : Good p then (R.red (if BadDia p a then x else X.dia a x)).map Sum.inl
        else {Sum.inr ⟨(if BadDia p a then x else X.dia a x), h⟩})
      = (if h : Good p then (R.red x).map Sum.inl else {Sum.inr ⟨x, h⟩}).map ((junkFR X F).dia a)
    by_cases hp : Good p
    · rw [dif_pos hp, dif_pos hp]
      refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
      by_cases hpa : p ∣ a
      · have e : (if BadDia p a then x else X.dia a x) = x := if_pos (⟨hp.1, hp.2, hpa⟩ : BadDia p a)
        refine (congrArg (fun z => Multiset.map Sum.inl (R.red z)) e).trans ?_
        refine Multiset.map_congr rfl fun y _ => ?_
        change Sum.inl y = Sum.inl ((junkF F).dia a y)
        exact congrArg Sum.inl (if_pos (⟨hp.1, hp.2, hpa⟩ : BadDia p a)).symm
      · have e : (if BadDia p a then x else X.dia a x) = X.dia a x := if_neg (not_badDia hpa)
        refine (congrArg (fun z => Multiset.map Sum.inl (R.red z)) e).trans ?_
        refine (congrArg (Multiset.map Sum.inl) ((h p hp.1 hp.2).red_dia a x hpa)).trans ?_
        refine (Multiset.map_map _ _ _).trans ?_
        exact Multiset.map_congr rfl fun y _ => (junkFR_inl_dia hpa y).symm
    · rw [dif_neg hp, dif_neg hp]
      exact (Multiset.map_singleton _ _).symm

theorem F2DiaLinkG.junkFR {X : X1Model} {F : F2Model} (h : F2DiaLinkG F) : F2DiaLink (junkFR X F) where
  dia_one hp h5 y := by
    obtain ⟨y, rfl⟩ := junkFR_surj ⟨hp, h5⟩ y
    change Sum.inl ((junkF F).dia 1 y) = Sum.inl y
    exact congrArg Sum.inl ((F2DiaLinkG.junk h).dia_one hp h5 y)
  dia_mul hp h5 a b y ha hb := by
    obtain ⟨y, rfl⟩ := junkFR_surj ⟨hp, h5⟩ y
    change Sum.inl ((junkF F).dia (a * b) y) = Sum.inl ((junkF F).dia a ((junkF F).dia b y))
    exact congrArg Sum.inl ((F2DiaLinkG.junk h).dia_mul hp h5 a b y ha hb)
  dia_mod hp h5 a y := by
    obtain ⟨y, rfl⟩ := junkFR_surj ⟨hp, h5⟩ y
    change Sum.inl ((junkF F).dia a y) = Sum.inl ((junkF F).dia (a % _) y)
    exact congrArg Sum.inl ((F2DiaLinkG.junk h).dia_mod hp h5 a y)

end Paper57.Stage4.Comp
