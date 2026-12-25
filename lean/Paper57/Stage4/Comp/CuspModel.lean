import Paper57.Stage4.Comp.PushRat
import Paper57.Stage3.Final

/-!
# Paper 57, Stage 4, track M: a joint model of the cusp links on the actual rational cusps

A **joint consistency witness** for the cusp-related (M) links of the endpoint, built on the actual rational
cusps of `X₁(p)` with the actual action of `Δ(p) = (ℤ/pℤ)^×/±1` and the actual quotient map to the rational
cusps of `X_H` (`02_notation.tex:14`: `Δ(p)` acts simply transitively on the rational cusps; the rational cusps of
`X_H` are their images). It is **not** a model of the curves: only the cuspidal part is faithful.

* Faithful (the actual objects): the closed points `y ∈ ZMod p` with `y ≠ 0`, `y.val ≤ p/2` are the rational
  cusps `⟨y⟩c₀` (one representative of each class `±y`), `⟨a⟩` acts by `y ↦ ±a y` (`canon`), all of degree `1`;
  specialisation of rational cusps is the identity (they reduce to the `𝔽₂`-rational cusps); `π` on rational cusps
  is `y ↦` the index `j < n` with `y ∈ r^j H`, and the labelling is `c_j = π(⟨r⟩^j c₀)` with the `r`, `H` of
  `PushRat.lean`.
* Toy (not the actual curve): the point `0 : ZMod p` stands for every non-cuspidal point (all witnesses map to
  it, so `X1Link` holds trivially); the other residues are inert points fixed by `⟨a⟩`; `A_q := 0` and
  `Principal := True` on `𝔽₂`-divisors; `FormalImm := True`; the closed points of `X_H` over `ℚ`, `Pic`, `J^ν` are
  trivial.

`joint` proves, for this one set of data, **simultaneously**: `X1Link`, the unguarded `RedLink` (so the Stage 3
junk convention is met by the actual cusp action, as diamonds act on the same set on both sides), `F2DiaLink`
(unguarded `dia_mod`), `F2Equiv`, `RatCuspLink` at every prime `p ≥ 5` (including `rat_free`, a genuine fact
about the action), `DiaAt` at every prime `p ≥ 5`, the six `PushRatLink` (so `push_rat` holds for the archive's
`r` and `H`) and the three `PushRatLinkG` (the `PushRatLink0` are their `PushRatLink.to0`), the six Stage 3
identifications with `push_rat` (`Ident97H`, …, `Ident61sH`), and the injectivity of the six labellings
(`label_inj`: the `h_j = r^j` are distinct modulo `H`, as `02_notation.tex:142` requires). `fiInputs` is a complete
Stage 3 `FIInputs10` on the same data, `ident53G` track G's identification at `53`, and `orb10_parity`,
`orb10_card` check the content of the (M) field `orb_eq` on the actual action.
-/

namespace Paper57.Stage4.Comp.CuspModel

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage2.Stab Paper57.Stage3.Unify Paper57.Stage3.Cert Paper57.Stage4.Comp

/-! ## The action of `Δ(p)` on the rational cusps -/

/-- `y` represents a rational cusp: `y ≠ 0` and `y` is the representative of `±y` with `y.val ≤ p/2`. -/
def Valid {p : ℕ} (y : ZMod p) : Prop := y ≠ 0 ∧ y.val ≤ p / 2

instance {p : ℕ} (y : ZMod p) : Decidable (Valid y) := by unfold Valid; infer_instance

/-- The representative of `±z`. -/
def canon {p : ℕ} (z : ZMod p) : ZMod p := if z.val ≤ p / 2 then z else -z

theorem canon_eq {p : ℕ} (z : ZMod p) : canon z = z ∨ canon z = -z := by
  unfold canon; split_ifs <;> simp

theorem canon_neg {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (z : ZMod p) : canon (-z) = canon z := by
  have := Fact.mk hp
  by_cases hz : z = 0
  · simp [hz]
  have hv := ZMod.neg_val z
  rw [if_neg hz] at hv
  have hlt := ZMod.val_lt z
  have hpos : 0 < z.val := (ZMod.val_pos).mpr hz
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd (hp.even_iff.mp he) (by omega)
    · exact Nat.odd_iff.mp ho)
  unfold canon
  by_cases h1 : z.val ≤ p / 2
  · rw [if_neg (by omega : ¬ (-z).val ≤ p / 2), if_pos h1, neg_neg]
  · rw [if_pos (by omega : (-z).val ≤ p / 2), if_neg h1]

theorem canon_valid {p : ℕ} (hp : p.Prime) {z : ZMod p} (hz : z ≠ 0) : Valid (canon z) := by
  have := Fact.mk hp
  unfold canon
  split_ifs with h
  · exact ⟨hz, h⟩
  · refine ⟨neg_ne_zero.mpr hz, ?_⟩
    rw [ZMod.neg_val, if_neg hz]
    have := ZMod.val_lt z; omega

theorem canon_of_valid {p : ℕ} {y : ZMod p} (hy : Valid y) : canon y = y := if_pos hy.2

theorem canon_mul_canon {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a z : ZMod p) :
    canon (a * canon z) = canon (a * z) := by
  rcases canon_eq z with h | h <;> rw [h]
  rw [mul_neg, canon_neg hp h5]

theorem natCast_ne_zero {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) : (a : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- `⟨a⟩` on closed points: `y ↦ ±a y` on the rational cusps, the identity elsewhere. -/
def dia {p : ℕ} (a : ℕ) (y : ZMod p) : ZMod p := if Valid y then canon ((a : ZMod p) * y) else y

/-! ## The models -/

/-- The closed points of `X₁(p)_{𝔽₂}` of the model. -/
def F : F2Model where
  Pt := fun p => ZMod p
  kind := fun y => if Valid y then FKind.ratCusp else FKind.ordinary
  deg := fun _ => 1
  dia := fun a y => dia a y

/-- The closed points of `X₁(p)` over `ℚ` of the model (`0` stands for every non-cuspidal point). -/
def X : X1Model where
  Cl := fun p => ZMod p
  deg := fun _ => 1
  IsCusp := fun y => Valid y
  dia := fun a y => dia a y
  pt := fun _ => 0

/-- The rational cusps. -/
def RC : RatCusps X where
  IsRat := fun y => Valid y

/-- Specialisation: the identity (rational cusps reduce to the `𝔽₂`-rational cusps). -/
def R : RedModel X F where
  red := fun x => {x}

/-- Toy Hecke data on `𝔽₂`-divisors: `A_q := 0`, every divisor principal. -/
noncomputable def H : HeckeF2 F where
  A := fun _ => 0
  Principal := fun _ => True

theorem dia_of_valid {p : ℕ} {a : ℕ} {y : ZMod p} (hy : Valid y) : dia a y = canon ((a : ZMod p) * y) :=
  if_pos hy

theorem dia_of_not_valid {p : ℕ} {a : ℕ} {y : ZMod p} (hy : ¬ Valid y) : dia a y = y := if_neg hy

theorem dia_valid {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) {y : ZMod p} (hy : Valid y) :
    Valid (dia a y) := by
  have := Fact.mk hp
  rw [dia_of_valid hy]
  exact canon_valid hp (mul_ne_zero (natCast_ne_zero hp ha) hy.1)

theorem dia_mul' {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (y : ZMod p) (ha : ¬ p ∣ a)
    (hb : ¬ p ∣ b) : dia (a * b) y = dia a (dia b y) := by
  by_cases hy : Valid y
  · rw [dia_of_valid (dia_valid hp hb hy), dia_of_valid hy, dia_of_valid hy, canon_mul_canon hp h5,
      Nat.cast_mul, mul_assoc]
  · rw [dia_of_not_valid hy, dia_of_not_valid hy, dia_of_not_valid hy]

theorem dia_mod' {p : ℕ} (a : ℕ) (y : ZMod p) : dia a y = dia (a % p) y := by
  unfold dia; rw [ZMod.natCast_mod]

theorem dia_one' {p : ℕ} (y : ZMod p) : dia 1 y = y := by
  by_cases hy : Valid y
  · rw [dia_of_valid hy, Nat.cast_one, one_mul, canon_of_valid hy]
  · exact dia_of_not_valid hy

theorem dia_neg' {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (y : ZMod p) : dia (p - 1) y = y := by
  have := Fact.mk hp
  by_cases hy : Valid y
  · have h1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [dia_of_valid hy, h1, neg_one_mul, canon_neg hp h5, canon_of_valid hy]
  · exact dia_of_not_valid hy

theorem F2DiaLink_F : F2DiaLink F where
  dia_one _ _ y := dia_one' y
  dia_mul hp h5 a b y ha hb := dia_mul' hp h5 a b y ha hb
  dia_mod _ _ a y := dia_mod' a y

theorem kind_dia' {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) (y : ZMod p) :
    F.kind (F.dia a y : F.Pt p) = F.kind y := by
  change (if Valid (dia a y) then FKind.ratCusp else FKind.ordinary) =
    (if Valid y then FKind.ratCusp else FKind.ordinary)
  by_cases hy : Valid y
  · rw [if_pos (dia_valid hp ha hy), if_pos hy]
  · unfold dia; rw [if_neg hy]

theorem F2Equiv_F : F2Equiv F H where
  deg_dia _ _ _ _ _ := rfl
  kind_dia hp _ a ha y := kind_dia' hp ha y
  dia_neg hp h5 y := dia_neg' hp h5 y
  A_dia _ _ _ _ _ _ := by simp [H]
  principal_dia _ _ _ _ _ := Iff.rfl

theorem DiaAt_F {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : DiaAt F p := DiaAt.of F2DiaLink_F F2Equiv_F hp h5

theorem X1Link_X : X1Link X where
  deg_pos _ := Nat.one_pos
  pt_not_cusp _ := fun h => h.1 rfl
  pt_deg_dvd _ := one_dvd _

theorem rat_free' {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (b : ℕ) (c : ZMod p) (hc : Valid c)
    (hfix : dia b c = c) : b % p = 1 ∨ b % p = p - 1 := by
  have := Fact.mk hp
  rw [dia_of_valid hc] at hfix
  have hb' : (b : ZMod p) = 1 ∨ (b : ZMod p) = -1 := by
    rcases canon_eq ((b : ZMod p) * c) with h | h <;> rw [h] at hfix
    · left; exact mul_right_cancel₀ hc.1 (hfix.trans (one_mul c).symm)
    · right
      have : (b : ZMod p) * c = -1 * c := by rw [neg_one_mul]; exact neg_eq_iff_eq_neg.mp hfix
      exact mul_right_cancel₀ hc.1 this
  rcases hb' with h | h
  · left
    have := (ZMod.natCast_eq_natCast_iff' b 1 p).mp (by rw [h, Nat.cast_one])
    rwa [Nat.one_mod_eq_one.mpr hp.one_lt.ne'] at this
  · right
    have h1 : ((b : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [h, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have := (ZMod.natCast_eq_natCast_iff' b (p - 1) p).mp h1
    rwa [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at this

theorem not_valid_dia {p a : ℕ} {x : ZMod p} (hx : ¬ Valid x) : ¬ Valid (dia a x) := by
  rw [dia_of_not_valid hx]; exact hx

theorem valid_of_kind {p : ℕ} {y : ZMod p} (hy : F.kind (y : F.Pt p) = FKind.ratCusp) : Valid y := by
  change (if Valid y then FKind.ratCusp else FKind.ordinary) = FKind.ratCusp at hy
  by_contra h; rw [if_neg h] at hy; exact absurd hy (by decide)

theorem valid_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Valid (1 : ZMod p) := by
  have := Fact.mk hp
  exact ⟨one_ne_zero, by rw [ZMod.val_one]; omega⟩

theorem dia_val_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {y : ZMod p} (hv : Valid y) :
    y = dia y.val (1 : ZMod p) := by
  have := Fact.mk hp
  rw [dia_of_valid (valid_one hp h5), mul_one, ZMod.natCast_zmod_val, canon_of_valid hv]

theorem not_dvd_val {p : ℕ} (hp : p.Prime) {y : ZMod p} (hv : Valid y) : ¬ p ∣ y.val := by
  have := Fact.mk hp
  intro hd; apply hv.1
  rw [← ZMod.natCast_zmod_val y]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

theorem RedLink_R : RedLink R where
  red_deg {p} x := (congrArg Multiset.sum (Multiset.map_singleton (fun _ : ZMod p => (1 : ℕ))
    (x : ZMod p))).trans (Multiset.sum_singleton 1)
  red_dia a x := (Multiset.map_singleton _ _).symm

theorem RatCuspLink_RC {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : RatCuspLink RC R p where
  rat_cusp _ h := h
  rat_deg _ _ := rfl
  rat_dia a c ha hc := dia_valid hp ha hc
  rat_free b c _ hc hfix := rat_free' hp h5 b c hc hfix
  dia_noncusp a x _ hx := not_valid_dia hx
  lift y hy := ⟨y, valid_of_kind hy, rfl⟩

/-! ## `X_H` on the rational cusps -/

/-- `π` on rational cusps at `(p, n, e, r)`: the first `j < n` with `y r^{-j} ∈ H̃` (`H̃ = {h : h^e = 1}`). -/
def idx (p n e r : ℕ) (y : ZMod p) : ℕ :=
  ((List.range n).find? fun j => decide ((y * (r : ZMod p) ^ (p - 1 - j)) ^ e = 1)).getD 0

/-- The parameters `(p, n, e, r)` of a formal-immersion key (`PushRat.lean`; junk `(1, 1, 1, 1)` elsewhere). -/
def params (p k : ℕ) : ℕ × ℕ × ℕ :=
  if p = 97 ∧ k = 20 then (8, 12, 5) else if p = 67 ∧ k = 21 then (11, 6, 2)
  else if p = 61 ∧ k = 21 then (15, 4, 2) else if p = 37 ∧ k = 11 then (18, 2, 2)
  else if p = 43 ∧ k = 16 then (21, 2, 3) else if p = 61 ∧ k = key61fi then (30, 2, 2) else (1, 1, 1)

/-- `π` on closed points at the key `(p, k)`: the label `j < n` of the image of a rational cusp, `1000` for the
other points (the non-cuspidal point of `X_H` of the model). -/
def img' (p k : ℕ) (x : ZMod p) : ℕ :=
  if Valid x then idx p (params p k).1 (params p k).2.1 (params p k).2.2 x else 1000

/-- Formal-immersion data of the model: closed points of `X_H` over `ℚ` and over `𝔽₂` are labels in `ℕ` (the labels
`< 1000` are the rational cusps), specialisation is the identity, `π_*` of a closed point is the label of its
image (faithful on the rational cusps); toy: `FormalImm := True`, `Pic(X_H) := ℤ` with the identity as degree (so
`J_H(ℚ) = 0`), `J^ν := 0`. -/
def FD : FIData X F where
  Cl := fun _ _ => ℕ
  IsCusp := fun z => z < 1000
  Pt := fun _ _ => ℕ
  red := fun z => {z}
  push := fun {p k} x => {img' p k x}
  pushF := fun {p k} y => {img' p k y}
  FormalImm := fun _ _ _ => True
  Pic := fun _ _ => ℤ
  pdeg := fun _ _ => AddMonoidHom.id ℤ
  Tgt := fun _ _ => Unit
  t := fun _ _ => 0
  TgtF := fun _ _ => Unit
  redT := fun _ _ => 0

theorem idx_lt (p n e r : ℕ) (y : ZMod p) : idx p n e r y < n ∨ idx p n e r y = 0 := by
  unfold idx
  cases h : (List.range n).find? (fun j => decide (((y * (r : ZMod p) ^ (p - 1 - j)) ^ e) = 1)) with
  | none => right; rfl
  | some j => left; exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem params_le (p k : ℕ) : (params p k).1 ≤ 30 := by
  unfold params; split_ifs <;> decide

theorem img'_lt {p k : ℕ} {x : ZMod p} (hx : Valid x) : img' p k x < 1000 := by
  unfold img'; rw [if_pos hx]
  rcases idx_lt p (params p k).1 (params p k).2.1 (params p k).2.2 x with h | h
  · have := params_le p k; omega
  · omega

theorem img'_ge {p k : ℕ} {x : ZMod p} (hx : ¬ Valid x) : ¬ img' p k x < 1000 := by
  unfold img'; rw [if_neg hx]; omega

/-- `FILinkAt` holds at every `(p, k)` in the model. -/
theorem FILinkAt_FD (p k : ℕ) : Paper57.Stage3.Unify.FILinkAt FD R p k where
  red_push x := (Multiset.singleton_bind _ _).trans (Multiset.singleton_bind (x : ZMod p)
    (fun y : ZMod p => ({img' p k y} : Multiset ℕ))).symm
  push_ne x := by
    change ({img' p k x} : Multiset ℕ) ≠ 0
    exact Multiset.singleton_ne_zero _
  push_cusp x hx z hz := by
    change z ∈ ({img' p k x} : Multiset ℕ) at hz
    rw [Multiset.mem_singleton.mp hz]
    exact img'_lt hx
  push_noncusp x hx z hz := by
    change z ∈ ({img' p k x} : Multiset ℕ) at hz
    rw [Multiset.mem_singleton.mp hz]
    exact img'_ge hx

/-- `π` is constant on `H`-orbits: the condition `(y r^{-j})^e = 1` only changes by `(±h)^e = 1`. -/
theorem idx_H {p n e r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : Even e) (y : ZMod p) (h : ℕ)
    (hh : h ^ e % p = 1) : idx p n e r (canon ((h : ZMod p) * y)) = idx p n e r y := by
  have := Fact.mk hp
  have hhe : (h : ZMod p) ^ e = 1 := by
    have := congrArg (fun m : ℕ => (m : ZMod p)) hh
    simpa [Nat.cast_pow, ZMod.natCast_mod] using this
  unfold idx
  congr 2
  funext j
  congr 1
  rcases canon_eq ((h : ZMod p) * y) with c | c <;> rw [c]
  · rw [mul_assoc, mul_pow, hhe, one_mul]
  · rw [neg_mul, neg_pow, he.neg_one_pow, one_mul, mul_assoc, mul_pow, hhe, one_mul]

/-- The labelling `c_j = π(⟨r⟩^j c₀)` (`c₀ = 1`). -/
def lab (p n e r : ℕ) (j : Fin n) : ℕ := idx p n e r (canon ((r : ZMod p) ^ (j : ℕ)))

/-- The model's `PushRatLink` at `(p, k)` with parameters `params p k = (n, e, r)`, given the labels `lab j = j`. -/
def pushRat {p k n e r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hpar : params p k = (n, e, r)) (he : Even e)
    (hlab : ∀ j : Fin n, lab p n e r j = j) :
    PushRatLink FD p k n e r (fun j : Fin n => (j : ℕ)) where
  img := fun y => idx p n e r y
  c0 := (1 : ZMod p)
  c0_rat := by
    change (if Valid (1 : ZMod p) then FKind.ratCusp else FKind.ordinary) = FKind.ratCusp
    rw [if_pos (valid_one hp h5)]
  trans y hy := ⟨(y : ZMod p).val, not_dvd_val hp (valid_of_kind hy), dia_val_one hp h5 (valid_of_kind hy)⟩
  push_pt y hy := by
    change ({img' p k y} : Multiset ℕ) = {idx p n e r y}
    unfold img'; rw [if_pos (valid_of_kind hy), hpar]
  img_H y hy h _ hh := by
    change idx p n e r (dia h (y : ZMod p)) = idx p n e r y
    rw [dia_of_valid (valid_of_kind hy)]
    exact idx_H hp h5 he y h hh
  label := by
    intro j
    have := Fact.mk hp
    change (j : ℕ) = idx p n e r (dia (r ^ (j : ℕ)) (1 : ZMod p))
    unfold dia
    rw [if_pos ⟨one_ne_zero, by rw [ZMod.val_one]; omega⟩, mul_one, Nat.cast_pow]
    exact (hlab j).symm

/-! ## The labels (kernel) -/

theorem lab97 : ∀ j : Fin 8, lab 97 8 12 5 j = j := by decide +kernel
theorem lab67 : ∀ j : Fin 11, lab 67 11 6 2 j = j := by decide +kernel
theorem lab61 : ∀ j : Fin 15, lab 61 15 4 2 j = j := by decide +kernel
theorem lab37 : ∀ j : Fin 18, lab 37 18 2 2 j = j := by decide +kernel
theorem lab43 : ∀ j : Fin 21, lab 43 21 2 3 j = j := by decide +kernel
theorem lab61s : ∀ j : Fin 30, lab 61 30 2 2 j = j := by decide +kernel

/-- **The joint witness** (see the module docstring for what is faithful and what is toy). -/
theorem joint :
    X1Link X ∧ RedLink R ∧ F2DiaLink F ∧ F2Equiv F H ∧
    (∀ p, p.Prime → 5 ≤ p → RatCuspLink RC R p) ∧ (∀ p, p.Prime → 5 ≤ p → DiaAt F p) ∧
    Nonempty (PushRatLink FD 97 20 8 12 5 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLink FD 67 21 11 6 2 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLink FD 61 21 15 4 2 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLink FD 37 11 18 2 2 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLink FD 43 16 21 2 3 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLink FD 61 key61fi 30 2 2 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLinkG FD 97 20 8 5 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLinkG FD 67 21 11 2 (fun j => (j : ℕ))) ∧
    Nonempty (PushRatLinkG FD 61 21 15 2 (fun j => (j : ℕ))) ∧
    Paper57.Stage3.Final2.IdentH.Ident97H FD (fun j => (j : ℕ)) ∧
    Paper57.Stage3.Final2.IdentH.Ident67H FD (fun j => (j : ℕ)) ∧
    Paper57.Stage3.Final2.IdentH.Ident61H FD (fun j => (j : ℕ)) ∧
    Paper57.Stage3.Final2.IdentH.Ident37cH FD (fun j => (j : ℕ)) ∧
    Paper57.Stage3.Cert2.Ident43cH FD (fun j => (j : ℕ)) ∧
    Paper57.Stage3.Cert3.Ident61sH FD (fun j => (j : ℕ)) := by
  have p97 := pushRat (k := 20) (by norm_num) (by norm_num) (by decide) (by decide) lab97
  have p67 := pushRat (k := 21) (by norm_num) (by norm_num) (by decide) (by decide) lab67
  have p61 := pushRat (k := 21) (by norm_num) (by norm_num) (by decide) (by decide) lab61
  have p37 := pushRat (k := 11) (by norm_num) (by norm_num) (by decide) (by decide) lab37
  have p43 := pushRat (k := 16) (by norm_num) (by norm_num) (by decide) (by decide) lab43
  have p61s := pushRat (k := key61fi) (by norm_num) (by norm_num) (by decide) (by decide) lab61s
  refine ⟨X1Link_X, RedLink_R, F2DiaLink_F, F2Equiv_F, fun p hp h5 => RatCuspLink_RC hp h5,
    fun p hp h5 => DiaAt_F hp h5, ⟨p97⟩, ⟨p67⟩, ⟨p61⟩, ⟨p37⟩, ⟨p43⟩, ⟨p61s⟩,
    ⟨p97.toG (by norm_num) (by norm_num)⟩, ⟨p67.toG (by norm_num) (by norm_num)⟩,
    ⟨p61.toG (by norm_num) (by norm_num)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ident97S.toH ⟨fun _ _ _ => trivial⟩ p97 (DiaAt_F (by norm_num) (by norm_num))
  · exact Ident67S.toH ⟨fun _ _ _ => trivial⟩ p67 (DiaAt_F (by norm_num) (by norm_num))
  · exact Ident61S.toH ⟨fun _ _ _ => trivial⟩ p61 (DiaAt_F (by norm_num) (by norm_num))
  · exact Ident37cS.toH ⟨fun _ _ _ => trivial⟩ p37 (DiaAt_F (by norm_num) (by norm_num))
  · exact Ident43cS.toH ⟨fun _ _ _ => trivial⟩ p43 (DiaAt_F (by norm_num) (by norm_num))
  · exact Ident61sS.toH ⟨fun _ _ _ => trivial⟩ p61s (DiaAt_F (by norm_num) (by norm_num))

/-- (kernel) The labellings are injective: the `r^j`, `j < n`, are distinct modulo `H` (`02_notation.tex:142`),
so the `c_j` are `n` distinct rational cusps of `X_H` (with `Cover`, all of them). -/
theorem label_inj :
    (∀ i j : Fin 8, lab 97 8 12 5 i = lab 97 8 12 5 j → i = j) ∧
    (∀ i j : Fin 11, lab 67 11 6 2 i = lab 67 11 6 2 j → i = j) ∧
    (∀ i j : Fin 15, lab 61 15 4 2 i = lab 61 15 4 2 j → i = j) ∧
    (∀ i j : Fin 18, lab 37 18 2 2 i = lab 37 18 2 2 j → i = j) ∧
    (∀ i j : Fin 21, lab 43 21 2 3 i = lab 43 21 2 3 j → i = j) ∧
    (∀ i j : Fin 30, lab 61 30 2 2 i = lab 61 30 2 2 j → i = j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i j h <;> apply Fin.ext
  · rwa [lab97 i, lab97 j] at h
  · rwa [lab67 i, lab67 j] at h
  · rwa [lab61 i, lab61 j] at h
  · rwa [lab37 i, lab37 j] at h
  · rwa [lab43 i, lab43 j] at h
  · rwa [lab61s i, lab61s j] at h

/-! ## A complete `FIInputs10` (the formal-immersion bundle of the Stage 3 endpoint) -/

section FIInputs

open Paper57.Stage3.Lemmas.FIMonoB Paper57.Stage3.Narrow.FIbRelD Paper57.Stage3.Kato

/-- Toy restriction maps (`V = W = 0`; `FormalImm := True` is surjectivity). -/
def monoIn : FIMonoInputs FD where
  D := { V := fun _ _ => Unit, W := fun _ _ _ => Unit, r := fun _ _ => (), res := fun _ _ _ _ => () }
  formalImm_iff _ := ⟨fun _ _ => ⟨(), rfl⟩, fun _ => trivial⟩
  res_surj _ _ _ _ := ⟨(), rfl⟩
  res_comp _ _ _ _ := rfl

theorem redD_FD {p k : ℕ} (D : Multiset ℕ) : FD.redD (p := p) (k := k) D = D :=
  (Multiset.bind_singleton D (fun z : ℕ => z)).trans (Multiset.map_id' D)

/-- `lem:fi` a) in the model (specialisation is the identity, so it is injective). -/
def fibIn : FIbInputs FD monoIn.D where
  B := { cls := fun D => (Multiset.card D : ℤ), c0 := fun _ _ => (1 : ℤ), fF := fun _ => () }
  c0_deg _ _ := rfl
  red_f _ _ _ := rfl
  fia _ _ xbar _ D₁ D₂ h1 h2 _ := by rw [← redD_FD D₁, ← redD_FD D₂, h1, h2]

/-- Toy Hecke data at the keys (`A_q := 0`, every endomorphism kills the `A_f` with `L(f, 1) = 0`). -/
def katoData : KatoData FD where
  Aq := fun _ _ _ => 0
  Hecke := fun _ _ => Set.univ
  KillsL0 := fun _ _ _ => True

/-- The record at a key: `t = A₃ ∘ 0`. -/
def katoKey (p k : ℕ) : KatoKey FD katoData p k where
  ι := Unit
  κ := fun _ => 0
  q := fun _ => 3
  emb := 0
  t_eq _ _ := rfl
  q_mem _ := by decide
  hecke _ := Set.mem_univ _
  kill _ := trivial

def katoIn : KatoBundle FD where
  K := katoData
  kato := { finite2 := fun _ _ α _ _ => ((Set.finite_singleton (0 : ℤ)).subset
              (fun c hc => Set.mem_singleton_iff.mpr hc)).image α
            torsion_b := fun _ _ _ _ _ _ _ => rfl }
  cusps r _ := katoKey r.p r.key
  k43 := katoKey 43 key43
  k61 := katoKey 61 key61fi

/-- **A complete `FIInputs10`** (the field `fi` of the Stage 3 endpoint `LocalInputs10`), for every `E` and `orb`:
faithful on the rational cusps, `π` and the labellings; toy on `FormalImm`, `Pic(X_H)`, `J^ν` and the Hecke data
(see the module docstring). Shows that the fields of `FIInputs10`, including the six identifications with
`push_rat`, are jointly consistent with the cusp links of `joint`. -/
noncomputable def fiInputs (E : ExcSets F) (orb : Bool → Multiset (F.Pt 53)) :
    Paper57.Stage3.FIInputs10 X F R E orb where
  FD := FD
  link pk _ := FILinkAt_FD pk.1 pk.2
  monoIn := monoIn
  fibIn := fibIn
  katoIn := katoIn
  cH43 := fun j => (j : ℕ)
  ident43c := Ident43cS.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := 16) (by norm_num) (by norm_num) (by decide) (by decide) lab43)
    (DiaAt_F (by norm_num) (by norm_num))
  cH97 := fun j => (j : ℕ)
  cH67 := fun j => (j : ℕ)
  cH61 := fun j => (j : ℕ)
  cH37 := fun j => (j : ℕ)
  ident97 := Ident97S.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := 20) (by norm_num) (by norm_num) (by decide) (by decide) lab97)
    (DiaAt_F (by norm_num) (by norm_num))
  ident67 := Ident67S.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := 21) (by norm_num) (by norm_num) (by decide) (by decide) lab67)
    (DiaAt_F (by norm_num) (by norm_num))
  ident61 := Ident61S.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := 21) (by norm_num) (by norm_num) (by decide) (by decide) lab61)
    (DiaAt_F (by norm_num) (by norm_num))
  ident37c := Ident37cS.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := 11) (by norm_num) (by norm_num) (by decide) (by decide) lab37)
    (DiaAt_F (by norm_num) (by norm_num))
  ident37 := ⟨fun _ _ _ _ => ⟨0, by norm_num, fun _ => trivial⟩⟩
  ident43 := ⟨fun _ _ _ _ _ _ => ⟨0, 0, le_rfl, by norm_num, fun _ => trivial⟩⟩
  cusp61 := fun j => (j : ℕ)
  ident61s := Ident61sS.toH ⟨fun _ _ _ => trivial⟩
    (pushRat (k := key61fi) (by norm_num) (by norm_num) (by decide) (by decide) lab61s)
    (DiaAt_F (by norm_num) (by norm_num))

/-- The labelling `c_k = ⟨2⟩^k c₀` of the `26` rational cusps of `X₁(53)_{𝔽₂}` (`2` is a primitive root modulo `53`). -/
def cusp53 (k : Fin 26) : F.Pt 53 := canon ((2 : ZMod 53) ^ (k : ℕ))

theorem cusp53_valid : ∀ k : Fin 26, Valid (canon ((2 : ZMod 53) ^ (k : ℕ))) := by decide +kernel
theorem cusp53_inj : ∀ i j : Fin 26, canon ((2 : ZMod 53) ^ (i : ℕ)) = canon ((2 : ZMod 53) ^ (j : ℕ)) →
    i = j := by decide +kernel
theorem cusp53_surj : ∀ c : ZMod 53, Valid c → ∃ k : Fin 26, canon ((2 : ZMod 53) ^ (k : ℕ)) = c := by
  decide +kernel

/-- Track G's identification at `53` (`Cert2.Ident53GH`, the field `ident53G` of `LocalInputs10`) in the model:
faithful on the labelling (`rat`, `inj`, `surj` are facts about the actual action), toy on `FormalImm`. -/
theorem ident53G : Paper57.Stage3.Cert2.Ident53GH FD (Paper57.Stage3.Cert.orbOf cusp53) cusp53 where
  rat k := by
    change (if Valid (canon ((2 : ZMod 53) ^ (k : ℕ))) then FKind.ratCusp else FKind.ordinary) = FKind.ratCusp
    rw [if_pos (cusp53_valid k)]
  inj i j h := cusp53_inj i j h
  surj c hc := cusp53_surj c (valid_of_kind hc)
  orb_eq _ := rfl
  ident _ _ _ := trivial

/-- (kernel) The content of the (M) field `orb_eq` of `Ident53H`, `Ident53GH` ("the two orbits of `⟨10⟩` are the
even and the odd cusps") on the actual action: `⟨10⟩` preserves the parity of the index of `c_k = ⟨2⟩^k c₀`,
and the `⟨10⟩`-orbit of `c₀` has `13` elements, so (each parity class having `13` elements) the two orbits are
exactly the two parity classes. -/
theorem orb10_parity : ∀ k : Fin 26, ∃ k' : Fin 26,
    canon ((10 : ZMod 53) * canon ((2 : ZMod 53) ^ (k : ℕ))) = canon ((2 : ZMod 53) ^ (k' : ℕ)) ∧
      (k' : ℕ) % 2 = (k : ℕ) % 2 := by decide +kernel

theorem orb10_card : (Finset.univ.image fun j : Fin 26 => canon ((10 : ZMod 53) ^ (j : ℕ))).card = 13 := by
  decide +kernel

end FIInputs

end Paper57.Stage4.Comp.CuspModel
