import Paper57.Stage2.Main

/-!
# Paper 57, Stage 3, track A: census links without the fields that follow from `lem:frob2`

Review `review/2026-12-23-stage2-A2-adversarial.md`, S2: with `StabInputs.frob2` (`lem:frob2`, (O),
at every prime `p ≥ 5`) and `F2DiaLink` ((M), the diamond operators on `X₁(p)_{𝔽₂}` form an action
of `(ℤ/pℤ)^×` and depend only on `a mod p`), the following Stage 2 census fields are consequences,
not independent (M/F) facts:

* `Census113Link.frob2` and `MixCensusLink.frob2` (literally `lem:frob2` at `113`, `73`, `89`,
  `109`);
* `Census61Link.ss15_fixed` (`SS₁₅` is fixed by `Δ(61)`): `2` is a primitive root modulo `61`, so
  every `a` prime to `61` is `≡ 2^k`, and `⟨2^k⟩` fixes a point fixed by `⟨2⟩`;
* `Census43Link.cube_fixed` (`σ³` fixes `SS₇` and `NC₇`): `2` has order `14` modulo `43`, so the
  subgroup `⟨2⟩` of `(ℤ/43)^×` is the group of `14`-th roots of unity and contains every cube;
* `Census41Link.ss5_sq` (`σ²` fixes `SS₅`): `2` has order `20` modulo `41`, so `⟨2⟩` is the group
  of squares.

The arithmetic is checked by `decide +kernel` (`pow2_61`, `cube_43`, `square_41`). This module
defines the narrower structures `Census113Core`, `Census61Core`, `Census43Core`, `Census41Core`,
`MixCensusCore` (the Stage 2 structures without those fields; all other fields are copied verbatim
with their categories) and proves the Stage 2 structures from them, `lem:frob2` and `F2DiaLink`
(`Census113Core.toLink`, ...).

The same structures also drop the per-level diamond facts `deg_dia`, `A_dia`, `A_dia2`, which
follow from one uniform (M) structure `F2Equiv F H` (the diamond operators on `X₁(p)_{𝔽₂}` preserve
degree, kind and principal divisors, `⟨-1⟩ = 1`, and `A_q` commutes with them, at every prime
`p ≥ 5`; review A3, W2); with it `Census37Core`, `OrdCensusCore` (without `deg_dia`), `HeckeNewCore`
(track A3's `HeckeNew` without `A_dia`) and Stage 2's `equiv53 : HeckeEquiv F H 53 2 26`
(`equiv53_of`, with `dia_period` from `⟨-1⟩ = 1` and `2^26 ≡ -1 (mod 53)`) are derived.
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab

/-- `lem:frob2` (as in `StabInputs.frob2`): `⟨2⟩` fixes every supersingular closed point and every
non-rational cusp of `X₁(p)_{𝔽₂}`, for every prime `p ≥ 5`. -/
def Frob2 (F : F2Model) : Prop :=
  ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p,
    (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) → F.dia 2 y = y

/-! ## Finite arithmetic (kernel) -/

/-- (finite, kernel) `2` is a primitive root modulo `61`: every non-zero residue is a power of `2`. -/
theorem pow2_61 : ∀ r < 61, r ≠ 0 → ∃ k < 60, 2 ^ k % 61 = r := by decide +kernel

/-- (finite, kernel) Every cube modulo `43` is a power of `2` (`2` has order `14` modulo `43`). -/
theorem cube_43 : ∀ r < 43, r ≠ 0 → ∃ k < 14, 2 ^ k % 43 = r ^ 3 % 43 := by decide +kernel

/-- (finite, kernel) Every square modulo `41` is a power of `2` (`2` has order `20` modulo `41`). -/
theorem square_41 : ∀ r < 41, r ≠ 0 → ∃ k < 20, 2 ^ k % 41 = r ^ 2 % 41 := by decide +kernel

/-! ## From `⟨2⟩`-fixed to `⟨b⟩`-fixed -/

section Fix

variable {F : F2Model}

/-- If `⟨2⟩` fixes `y` and `b ≡ 2^k (mod p)`, then `⟨b⟩` fixes `y`. -/
theorem fix_of_pow2 (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {y : F.Pt p}
    (hy : F.dia 2 y = y) {b k : ℕ} (hb : 2 ^ k % p = b % p) : F.dia b y = y := by
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  rw [hF.dia_mod hp h5 b y, ← hb, ← hF.dia_mod hp h5 (2 ^ k) y]
  exact F2DiaLink.pow_fix hF hp h5 h2 hy k

theorem not_dvd_of_isDiamondOrder {p a k : ℕ} (hp : p.Prime) (h : IsDiamondOrder p a k) :
    ¬ p ∣ a := by
  intro hd
  obtain ⟨hk, h1, -⟩ := h
  have h0 : a ^ k % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd (by omega))
  have hp2 := hp.two_le
  omega

theorem coprime_not_dvd {p a : ℕ} (hp : p.Prime) (h : Nat.Coprime a p) : ¬ p ∣ a := by
  intro hd
  have := Nat.Coprime.coprime_dvd_left hd h
  rw [Nat.coprime_self] at this
  exact hp.one_lt.ne' this

theorem not_dvd_sq {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) : ¬ p ∣ a * a :=
  fun h => ((hp.dvd_mul).mp h).elim ha ha

/-- `⟨a⟩^[2] y = ⟨a²⟩ y`. -/
theorem iter2 (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (y : F.Pt p) : (F.dia a)^[2] y = F.dia (a ^ 2) y := by
  have e : (F.dia a)^[2] y = F.dia a (F.dia a y) := rfl
  rw [e, ← hF.dia_mul hp h5 a a y ha ha, pow_two]

/-- `⟨a⟩^[3] y = ⟨a³⟩ y`. -/
theorem iter3 (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a)
    (y : F.Pt p) : (F.dia a)^[3] y = F.dia (a ^ 3) y := by
  have e : (F.dia a)^[3] y = F.dia a (F.dia a (F.dia a y)) := rfl
  rw [e, ← hF.dia_mul hp h5 a a y ha ha, ← hF.dia_mul hp h5 a (a * a) y ha (not_dvd_sq hp ha),
    show a * (a * a) = a ^ 3 by ring]

/-- **`Census61Link.ss15_fixed` from `lem:frob2`**: every supersingular closed point of
`X₁(61)_{𝔽₂}` (in particular `SS₁₅`) is fixed by all of `Δ(61)`. -/
theorem ss15_fixed_of (hF : F2DiaLink F) (frob2 : Frob2 F) :
    ∀ y : F.Pt 61, F.kind y = FKind.supersingular → F.deg y = 15 →
      ∀ a, Nat.Coprime a 61 → F.dia a y = y := by
  intro y hy _ a ha
  have hp : (61 : ℕ).Prime := by norm_num
  have h0 : a % 61 ≠ 0 := fun h => coprime_not_dvd hp ha (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k, -, hk⟩ := pow2_61 (a % 61) (Nat.mod_lt _ (by norm_num)) h0
  exact fix_of_pow2 hF hp (by norm_num) (frob2 hp (by norm_num) y (Or.inl hy)) hk

/-- **`Census43Link.cube_fixed` from `lem:frob2`**: `σ³` fixes every supersingular closed point and
every non-rational cusp of `X₁(43)_{𝔽₂}` (in particular `SS₇`, `NC₇`), for every `σ = ⟨a⟩` of
order `21` in `Δ(43)`. -/
theorem cube_fixed_of (hF : F2DiaLink F) (frob2 : Frob2 F) :
    ∀ y : F.Pt 43, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
      F.deg y = 7 → ∀ a, IsDiamondOrder 43 a 21 → (F.dia a)^[3] y = y := by
  intro y hy _ a ha
  have hp : (43 : ℕ).Prime := by norm_num
  have hnd := not_dvd_of_isDiamondOrder hp ha
  have h0 : a % 43 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k, -, hk⟩ := cube_43 (a % 43) (Nat.mod_lt _ (by norm_num)) h0
  rw [iter3 hF hp (by norm_num) hnd y]
  exact fix_of_pow2 hF hp (by norm_num) (frob2 hp (by norm_num) y hy)
    (by rw [hk, ← Nat.pow_mod])

/-- **`Census41Link.ss5_sq` from `lem:frob2`**: `σ²` fixes every supersingular closed point of
`X₁(41)_{𝔽₂}` (in particular `SS₅`), for every `σ = ⟨a⟩` of order `20` in `Δ(41)`. -/
theorem ss5_sq_of (hF : F2DiaLink F) (frob2 : Frob2 F) :
    ∀ y : F.Pt 41, F.kind y = FKind.supersingular → F.deg y = 5 →
      ∀ a, IsDiamondOrder 41 a 20 → (F.dia a)^[2] y = y := by
  intro y hy _ a ha
  have hp : (41 : ℕ).Prime := by norm_num
  have hnd := not_dvd_of_isDiamondOrder hp ha
  have h0 : a % 41 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k, -, hk⟩ := square_41 (a % 41) (Nat.mod_lt _ (by norm_num)) h0
  rw [iter2 hF hp (by norm_num) hnd y]
  exact fix_of_pow2 hF hp (by norm_num) (frob2 hp (by norm_num) y (Or.inl hy))
    (by rw [hk, ← Nat.pow_mod])

/-- (finite, kernel) The mixed levels `73, 89, 109` are primes `≥ 5`. -/
theorem mix_prime : ∀ L ∈ MixLevels.all, L.p.Prime ∧ 5 ≤ L.p := by decide

end Fix

/-- (finite, kernel) Every `7`-th power modulo `113` is a power of `40` (`40` has order `16`
modulo `113`, so `⟨40⟩` is the group of `16`-th roots of unity, and `(r⁷)^16 = r^112 = 1`). -/
theorem pow7_113 : ∀ r < 113, r ≠ 0 → ∃ k < 16, 40 ^ k % 113 = r ^ 7 % 113 := by decide +kernel

/-- `⟨a⟩^[n] y = ⟨aⁿ⟩ y` (for `p ∤ a`). -/
theorem iter_pow' {F : F2Model} (hF : F2DiaLink F) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ}
    (ha : ¬ p ∣ a) (y : F.Pt p) : ∀ n, (F.dia a)^[n] y = F.dia (a ^ n) y
  | 0 => by rw [pow_zero, hF.dia_one hp h5 y]; rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_pow' hF hp h5 ha y n, pow_succ',
      hF.dia_mul hp h5 a (a ^ n) y ha (fun h => ha (hp.dvd_of_dvd_pow h))]

/-- **`Census113Link.exc_fix` from the stabiliser fact `StabFix.o8`** (`⟨40⟩` fixes `O₈`,
`degree16/stabilizers.log:20–21`) and `o8_orbit` (the orbit of source `2` lies in `O₈`): for `σ = ⟨a⟩`
of order `56`, `σ⁷ = ⟨a⁷⟩` and `a⁷ ≡ 40^k (mod 113)` (`pow7_113`). -/
theorem exc_fix_of {F : F2Model} {E : ExcSets F} {rep : ℕ → F.Pt 113} (hF : F2DiaLink F)
    (o8 : ∀ y ∈ E.O8_113, F.dia 40 y = y)
    (o8_orbit : ∀ a, Nat.Coprime a 113 → F.dia a (rep 2) ∈ E.O8_113) :
    ∀ a, IsDiamondOrder 113 a 56 → ∀ b, Nat.Coprime b 113 →
      (F.dia a)^[7] (F.dia b (rep 2)) = F.dia b (rep 2) := by
  intro a ha b hb
  have hp : (113 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 113 := by norm_num
  have hnd := not_dvd_of_isDiamondOrder hp ha
  have h0 : a % 113 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k, -, hk⟩ := pow7_113 (a % 113) (Nat.mod_lt _ (by norm_num)) h0
  have h40 : ¬ 113 ∣ 40 := by norm_num
  have hy := o8 _ (o8_orbit b hb)
  rw [iter_pow' hF hp h5 hnd _ 7, hF.dia_mod hp h5, Nat.pow_mod a 7 113, ← hk, ← hF.dia_mod hp h5]
  exact F2DiaLink.pow_fix hF hp h5 h40 hy k

/-! ## The diamond action on `X₁(p)_{𝔽₂}`, uniformly in `p` -/

/-- (M) The facts about the diamond operators on `X₁(p)_{𝔽₂}` and on its divisors used by the
sieve, stated once for every prime `p ≥ 5` and every `a` prime to `p` (they are properties of the
actual curve: `⟨a⟩` is an automorphism of `X₁(p)_{𝔽₂}` defined over `𝔽₂`, so it preserves degrees,
the kind of a closed point and principal divisors; `⟨-1⟩ = 1` since `(E, -P) ≅ (E, P)`; the Hecke
operators commute with the diamond operators). Replaces the per-level Stage 2 fields
`Census{37,41,43,113}Link.deg_dia`, `OrdCensusLink.deg_dia`, `Census{41,43,61,113}Link.A_dia`,
`MixCensusLink.A_dia2`, the whole of `HeckeEquiv F H 53 2 26` (`equiv53`, with `dia_period` derived
from `dia_neg` and `2^26 ≡ -1 (mod 53)`) and `HeckeNew.A_dia` (review A3, W2). `A_dia` is stated for
every `q`, as the Stage 2 per-level fields were: `H.A q` is the reduction of `A_q` only for odd
primes `q ≠ p` (`HeckeNew.A_def`), and for other `q` it is unconstrained data (take `0`). -/
structure F2Equiv (F : F2Model) (H : HeckeF2 F) : Prop where
  /-- (M) `⟨a⟩` preserves the degree of a closed point -/
  deg_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ y : F.Pt p, F.deg (F.dia a y) = F.deg y
  /-- (M) `⟨a⟩` preserves the kind of a closed point -/
  kind_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ y : F.Pt p,
    F.kind (F.dia a y) = F.kind y
  /-- (M) `⟨-1⟩` acts trivially on closed points -/
  dia_neg : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, F.dia (p - 1) y = y
  /-- (M) `A_q` commutes with `⟨a⟩` on divisors. Junk convention (review A, should-fix 1): `H.A q` is
  the reduction of `A_q` only for odd primes `q ≠ p` (`HeckeNewCore.A_def`); for every other `q`
  (`q = 2`, `q = p`, `q` composite, `q = 0`) the paper does not define `A_q`, `H.A q` is unconstrained
  data, and the field holds with the convention `H.A q := 0`. All uses of `H.A` in `Stage2/` and
  `Stage3/Unify/` are at a variable `q`. -/
  A_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ (q : ℕ) (B : F.Div p),
    H.A q (F.tr (F.dia a) B) = F.tr (F.dia a) (H.A q B)
  /-- (M) the push-forward along the automorphism `⟨a⟩` of a principal divisor is principal, and
  conversely -/
  principal_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ a, ¬ p ∣ a → ∀ B : F.Div p,
    H.Principal (F.tr (F.dia a) B) ↔ H.Principal B

/-! ## The narrower census structures -/

/-- `Census113Link` without the fields `frob2` (`lem:frob2`), `deg_dia`, `A_dia` (`F2Equiv`) and
`exc_fix` (proved from `o8_orbit` and the stabiliser fact `StabFix.o8`, `exc_fix_of`). The other fields
are copied verbatim, with their categories. -/
structure Census113Core (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 113) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level113.nSrc → F.deg (rep i) = srcDeg Level113.blocks i
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 113, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt113 rep y ∧ F.deg y ∈ Level113.ordDegs
  /-- (M/F) Table 5 at `113` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 113, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 113
  /-- (M/F) the orbit of source `2` lies in `O₈` (the `7` closed points fixed by `⟨40⟩`) -/
  o8_orbit : ∀ a, Nat.Coprime a 113 → F.dia a (rep 2) ∈ E.O8_113

/-- `Census113Link` from `Census113Core` and `lem:frob2` at `113`. -/
theorem Census113Core.toLink {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 113}
    (c : Census113Core F H E rep) (eqv : F2Equiv F H) (hF : F2DiaLink F) (frob2 : Frob2 F)
    (o8 : ∀ y ∈ E.O8_113, F.dia 40 y = y) : Census113Link F H E rep where
  rep_deg := c.rep_deg
  deg_dia := fun a ha y => eqv.deg_dia (by norm_num) (by norm_num) a (coprime_not_dvd (by norm_num) ha) y
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  frob2 := frob2 (by norm_num) (by norm_num)
  A_dia := fun a ha q B => eqv.A_dia (by norm_num) (by norm_num) a
    (coprime_not_dvd (by norm_num) ha) q B
  exc_fix := exc_fix_of hF o8 c.o8_orbit
  o8_orbit := c.o8_orbit

/-- `Census61Link` without the field `ss15_fixed` (proved from `lem:frob2`, `ss15_fixed_of`). -/
structure Census61Core (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 61) :
    Prop where
  /-- (M/F) ordinary census in degree `≤ 22` -/
  complete_ord : ∀ y : F.Pt 61, F.kind y = FKind.ordinary → F.deg y ≤ 22 →
    IsCensusPt61 rep y ∧ F.deg y ∈ Level61.ordDegs
  /-- (M/F) Table 5 at `61` in degree `≤ 22` -/
  complete_non : ∀ y : F.Pt 61, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 22 → (toKind (F.kind y), F.deg y) ∈ table5Types 61
  /-- (M/F) the `Δ(61)`-orbit of the archive source `2921` lies in the exceptional set `O₂₀` of
  Table 7 (`degree21/relative61_o20_independent.json`: degree `20`, closed orbit of length `6`) -/
  o20_orbit : ∀ a, Nat.Coprime a 61 → F.dia a (rep Level61.o20Src) ∈ E.O20_61

/-- `Census61Link` from `Census61Core`, `lem:frob2` and `F2DiaLink`. -/
theorem Census61Core.toLink {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 61}
    (c : Census61Core F H E rep) (eqv : F2Equiv F H) (hF : F2DiaLink F)
    (frob2 : Frob2 F) : Census61Link F H E rep where
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  ss15_fixed := ss15_fixed_of hF frob2
  A_dia := fun a ha q B => eqv.A_dia (by norm_num) (by norm_num) a
    (coprime_not_dvd (by norm_num) ha) q B
  o20_orbit := c.o20_orbit

/-- `Census43Link` without the field `cube_fixed` (proved from `lem:frob2`, `cube_fixed_of`). -/
structure Census43Core (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 43) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level43.nSrc → F.deg (rep i) = srcDeg Level43.blocks i
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 43, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt43 rep y ∧ F.deg y ∈ Level43.ordDegs
  /-- (M/F) Table 5 at `43` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 43, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 43
  /-- (M/F) the orbit of source `29` lies in `O₁₂` -/
  o12_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 29) ∈ E.O12_43
  /-- (M/F) the orbit of source `91` lies in `O₁₄` -/
  o14_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 91) ∈ E.O14_43
  /-- (M/F) the orbits of sources `207` and `221` lie in `O₁₅` -/
  o15_orbit : ∀ a, Nat.Coprime a 43 → F.dia a (rep 207) ∈ E.O15_43 ∧ F.dia a (rep 221) ∈ E.O15_43

/-- `Census43Link` from `Census43Core`, `lem:frob2` and `F2DiaLink`. -/
theorem Census43Core.toLink {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 43}
    (c : Census43Core F H E rep) (eqv : F2Equiv F H) (hF : F2DiaLink F)
    (frob2 : Frob2 F) : Census43Link F H E rep where
  rep_deg := c.rep_deg
  deg_dia := fun a ha y => eqv.deg_dia (by norm_num) (by norm_num) a (coprime_not_dvd (by norm_num) ha) y
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  cube_fixed := cube_fixed_of hF frob2
  A_dia := fun a ha q B => eqv.A_dia (by norm_num) (by norm_num) a
    (coprime_not_dvd (by norm_num) ha) q B
  o12_orbit := c.o12_orbit
  o14_orbit := c.o14_orbit
  o15_orbit := c.o15_orbit

/-- `Census41Link` without the field `ss5_sq` (proved from `lem:frob2`, `ss5_sq_of`). -/
structure Census41Core (F : F2Model) (H : HeckeF2 F) (E : ExcSets F) (rep : ℕ → F.Pt 41) :
    Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level41.nSrc → F.deg (rep i) = srcDeg Level41.blocks i
  /-- (M/F) ordinary census in degree `≤ 16` -/
  complete_ord : ∀ y : F.Pt 41, F.kind y = FKind.ordinary → F.deg y ≤ 16 →
    IsCensusPt41 rep y ∧ F.deg y ∈ Level41.ordDegs
  /-- (M/F) Table 5 at `41` in degree `≤ 16` -/
  complete_non : ∀ y : F.Pt 41, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 16 → (toKind (F.kind y), F.deg y) ∈ table5Types 41
  /-- (M/F) the orbit of source `79` lies in `O₁₄` (`prop:41`: the `10` reductions of the
  degree-`14` points of the explicit point of Section 3 and its translates) -/
  o14_orbit : ∀ a, Nat.Coprime a 41 → F.dia a (rep 79) ∈ E.O14_41

/-- `Census41Link` from `Census41Core`, `lem:frob2` and `F2DiaLink`. -/
theorem Census41Core.toLink {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 41}
    (c : Census41Core F H E rep) (eqv : F2Equiv F H) (hF : F2DiaLink F)
    (frob2 : Frob2 F) : Census41Link F H E rep where
  rep_deg := c.rep_deg
  deg_dia := fun a ha y => eqv.deg_dia (by norm_num) (by norm_num) a (coprime_not_dvd (by norm_num) ha) y
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  ss5_sq := ss5_sq_of hF frob2
  A_dia := fun a ha q B => eqv.A_dia (by norm_num) (by norm_num) a
    (coprime_not_dvd (by norm_num) ha) q B
  o14_orbit := c.o14_orbit

/-- `MixCensusLink` without the field `frob2` (proved from `lem:frob2`, `MixCensusCore.toLink`). -/
structure MixCensusCore (F : F2Model) (H : HeckeF2 F) (L : MixLevel) (rep : ℕ → F.Pt L.p) :
    Prop where
  /-- (M/F) ordinary census: every ordinary closed point of degree `≤ dmax` is a census point,
  of one of the ordinary degrees of the census -/
  complete_ord : ∀ y : F.Pt L.p, F.kind y = FKind.ordinary → F.deg y ≤ L.dmax →
    IsCensusPtM L rep y ∧ F.deg y ∈ L.ordDegs
  /-- (M/F) Table 5: every supersingular point and non-rational cusp of degree `≤ dmax` has a
  `(kind, degree)` listed in Table 5 at `p` -/
  complete_non : ∀ y : F.Pt L.p, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ L.dmax → (toKind (F.kind y), F.deg y) ∈ table5Types L.p

/-- `MixCensusLink` from `MixCensusCore` and `lem:frob2` (at `L.p ∈ {73, 89, 109}`). -/
theorem MixCensusCore.toLink {F : F2Model} {H : HeckeF2 F} {L : MixLevel} {rep : ℕ → F.Pt L.p}
    (c : MixCensusCore F H L rep) (hL : L ∈ MixLevels.all) (eqv : F2Equiv F H)
    (frob2 : Frob2 F) :
    MixCensusLink F H L rep where
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  frob2 := frob2 (mix_prime L hL).1 (mix_prime L hL).2
  A_dia2 := fun q B => eqv.A_dia (mix_prime L hL).1 (mix_prime L hL).2 2
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; have := (mix_prime L hL).2; omega) q B

/-- `Census37Link` without the field `deg_dia` (from `F2Equiv`). -/
structure Census37Core (F : F2Model) (E : ExcSets F) (rep : ℕ → F.Pt 37) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ Level37.nSrc → F.deg (rep i) = srcDeg Level37.blocks i
  /-- (M/F) ordinary census in degree `≤ 11` -/
  complete_ord : ∀ y : F.Pt 37, F.kind y = FKind.ordinary → F.deg y ≤ 11 →
    IsCensusPt37 rep y ∧ F.deg y ∈ Level37.ordDegs
  /-- (M/F) Table 5 at `37` in degree `≤ 11` (only `SS₉`) -/
  complete_non : ∀ y : F.Pt 37, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) →
    F.deg y ≤ 11 → (toKind (F.kind y), F.deg y) ∈ table5Types 37
  /-- (M/F) the orbit of source `1` (3 points of degree 6 fixed by `⟨8⟩`) lies in `O₆` -/
  o6_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 1) ∈ E.O6_37
  /-- (M/F) the orbit of source `5` (2 points of degree 9 fixed by `⟨4⟩`) lies in `O₉` -/
  o9_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 5) ∈ E.O9_37
  /-- (M/F) the orbit of source `13` (9 points of degree 10 fixed by `⟨6⟩`) lies in `O₁₀a` -/
  o10a_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 13) ∈ E.O10a_37
  /-- (M/F) the orbit of source `12` (the reductions of the degree-10 points of the explicit point
  of order 37 of Section 3, `audit11/stabilizers.log:12`: `AUDIT37_DECIC_WITNESS_MATCH source=12`)
  lies in `O₁₀b` -/
  o10b_orbit : ∀ a, Nat.Coprime a 37 → F.dia a (rep 12) ∈ E.O10b_37

/-- `Census37Link` from `Census37Core` and `F2Equiv`. -/
theorem Census37Core.toLink {F : F2Model} {H : HeckeF2 F} {E : ExcSets F} {rep : ℕ → F.Pt 37}
    (c : Census37Core F E rep) (eqv : F2Equiv F H) : Census37Link F E rep where
  rep_deg := c.rep_deg
  deg_dia := fun a ha y => eqv.deg_dia (by norm_num) (by norm_num) a (coprime_not_dvd (by norm_num) ha) y
  complete_ord := c.complete_ord
  complete_non := c.complete_non
  o6_orbit := c.o6_orbit
  o9_orbit := c.o9_orbit
  o10a_orbit := c.o10a_orbit
  o10b_orbit := c.o10b_orbit

/-- (finite, kernel) The ordinary-only levels are primes `≥ 5`. -/
theorem ord_prime : ∀ L ∈ OrdLevels.all, L.p.Prime ∧ 5 ≤ L.p := by decide

/-- `OrdCensusLink` without the field `deg_dia` (from `F2Equiv`). -/
structure OrdCensusCore (F : F2Model) (L : OrdLevel) (rep : ℕ → F.Pt L.p) : Prop where
  /-- (M/F) the degree of the closed point of source `i` is its census degree -/
  rep_deg : ∀ i, 1 ≤ i → i ≤ L.nSrc → F.deg (rep i) = srcDeg L.blocks i
  /-- (M/F) every source is ordinary -/
  rep_kind : ∀ i, 1 ≤ i → i ≤ L.nSrc → F.kind (rep i) = FKind.ordinary
  /-- (M/F) census completeness: every closed point of degree `≤ dmax` which is not an
  `𝔽₂`-rational cusp is a census point -/
  complete : ∀ y : F.Pt L.p, F.kind y ≠ FKind.ratCusp → F.deg y ≤ L.dmax → IsCensusPt L rep y

/-- `OrdCensusLink` from `OrdCensusCore` and `F2Equiv`. -/
theorem OrdCensusCore.toLink {F : F2Model} {H : HeckeF2 F} {L : OrdLevel} {rep : ℕ → F.Pt L.p}
    (c : OrdCensusCore F L rep) (hL : L ∈ OrdLevels.all) (eqv : F2Equiv F H) :
    OrdCensusLink F L rep where
  rep_deg := c.rep_deg
  rep_kind := c.rep_kind
  deg_dia := fun a ha y => eqv.deg_dia (ord_prime L hL).1 (ord_prime L hL).2 a
    (coprime_not_dvd (ord_prime L hL).1 ha) y
  complete := c.complete

/-- (finite, kernel) `2^26 ≡ -1 (mod 53)`. -/
theorem pow2_26_53 : 2 ^ 26 % 53 = 53 - 1 := by decide

/-- **Stage 2's `equiv53 : HeckeEquiv F H 53 2 26`** from `F2Equiv` and `F2DiaLink`:
`dia_period` because `⟨2⟩^26 = ⟨2^26⟩ = ⟨-1⟩ = 1`. -/
theorem equiv53_of {F : F2Model} {H : HeckeF2 F} (eqv : F2Equiv F H) (hF : F2DiaLink F) :
    HeckeEquiv F H 53 2 26 := by
  have hp : (53 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 53 := by norm_num
  have h2 : ¬ 53 ∣ 2 := by norm_num
  refine ⟨eqv.deg_dia hp h5 2 h2, eqv.kind_dia hp h5 2 h2, fun y => ?_, eqv.A_dia hp h5 2 h2,
    eqv.principal_dia hp h5 2 h2⟩
  rw [iter_pow' hF hp h5 h2 y 26, hF.dia_mod hp h5, pow2_26_53]
  exact eqv.dia_neg hp h5 y

/-- Track A3's `HeckeNew` without the field `A_dia` (from `F2Equiv`, review A3 W2). The other
fields are copied verbatim, with their categories. -/
structure HeckeNewCore {X : X1Model} {F : F2Model} (R : RedModel X F) (H : HeckeF2 F) (P : X1Pic X)
    (RC : RatCusps X) (RP : X1RedPic P R) (T : Hecke.HeckeOps P F) : Prop where
  /-- (M) the rational point `c₀` of track C's `X1Pic` is a rational cusp -/
  c0_rat : ∀ p, p.Prime → 5 ≤ p → RC.IsRat (P.c0 p)
  /-- (M) `T_q` on `Pic p` is induced by `T_q` on divisors (as track C's `T2_cls`) -/
  Tq_cls : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ x : X.Cl p,
    P.divCls (T.Tq q x) = T.TqP p q (P.cls x)
  /-- (M, the meaning of track A's `H.A`) `H.A q` is `A_q = T_q - 1 - q⟨q⟩` on divisors of
  `X₁(p)_{𝔽₂}`: `H.A q y = T_q y - y - q⟨q⟩y` for a closed point `y` -/
  A_def : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ y : F.Pt p,
    H.A q (Finsupp.single y 1) =
      F.divOf (T.TqF q y) - Finsupp.single y 1 - (q : ℤ) • Finsupp.single (F.dia q y) 1
  /-- (M) reduction modulo `2` commutes with `T_q` (`q` odd, `q ≠ p`: the two degeneracy maps
  `X₁(p; q) → X₁(p)` are finite and flat over `ℤ_{(2)}`, also at the cusps, so pull-back and
  push-forward of divisors commute with specialisation; review A3, W1) -/
  red_Tq : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ x : X.Cl p,
    (T.Tq q x).bind R.red = (R.red x).bind (T.TqF q)
  /-- (M, the meaning of `Principal`) a divisor of `X₁(p)_{𝔽₂}` whose class in
  `Pic(X₁(p)_{𝔽₂})` is `0` is principal -/
  principal_of_cls : ∀ p, p.Prime → 5 ≤ p → ∀ B : F.Div p, Hecke.clsDivF RP p B = 0 →
    H.Principal B
  /-- (E) `lem:torsion` b) for odd `q` (`H` trivial): for an odd prime `q ≠ p`,
  `A_q = T_q - 1 - q⟨q⟩` kills `J₁(p)(ℚ)_tors` (Eichler–Shimura and `[katz, Appendix]`). `P.J p`, the
  classes of degree `0` in `Pic p`, is `J₁(p)(ℚ)` because `X₁(p)` has the rational point `c₀`
  (review A3, W5). -/
  torsion_b : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p →
    ∀ c ∈ P.J p, IsOfFinAddOrder c → T.AqP p q c = 0
  /-- (E) `lem:torsion` c) at the rational cusps, odd `q ≠ p`: `T_q c = c + q⟨q⟩c` as divisors
  (`[DKSS]`, remark after Proposition 2.4, `[parent]`, Sections 1.5 and 2.4; checked numerically by
  review A3, S1) -/
  Tq_rat : ∀ p, p.Prime → 5 ≤ p → ∀ q, q.Prime → q ≠ 2 → q ≠ p → ∀ c : X.Cl p, RC.IsRat c →
    T.Tq q c = c ::ₘ Multiset.replicate q (X.dia q c)

/-- Track A3's `HeckeNew` from `HeckeNewCore` and `F2Equiv`. -/
theorem HeckeNewCore.toHeckeNew {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : Hecke.HeckeOps P F}
    (c : HeckeNewCore R H P RC RP T) (eqv : F2Equiv F H) : Hecke.HeckeNew R H P RC RP T where
  c0_rat := c.c0_rat
  Tq_cls := c.Tq_cls
  A_def := c.A_def
  red_Tq := c.red_Tq
  A_dia := fun _ hp h5 _ _ _ _ a ha B => eqv.A_dia hp h5 a ha _ B
  principal_of_cls := c.principal_of_cls
  torsion_b := c.torsion_b
  Tq_rat := c.Tq_rat

end Paper57.Stage3.Unify
