import Paper57.Stage3.Final2.IdentH
import Paper57.Stage3.Cert2.IdentGH
import Paper57.Stage3.Cert3.Ident61s

/-!
# Paper 57, Stage 4, track M: `push_rat` from a narrower link on `FIData`

The six identifications of tracks C, G, I (`Final2.IdentH.Ident97H`, `Ident67H`, `Ident61H`, `Ident37cH`,
`Cert2.Ident43cH`, `Cert3.Ident61sH`) carry the (M) field

  `push_rat : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∃ j, FD.pushF (k := k) y = {cuspH j}`

("`π : X₁(p) → X_H` maps each `𝔽₂`-rational cusp to one of the labelled cusps `c_j`, with multiplicity one"),
which is not implied by the Stage 2 links (review C: `FIData.pushF` is unconstrained). Here it is **derived**
(`push_rat_of`) from `PushRatLink` (the narrower (M) facts the paper uses; manuscript the manuscript source at `b887569`,
`02_notation.tex` line 14 and the
paragraph before `lem:fi`, line 142) and the diamond facts at `p` that the endpoint already has
(`DiaAt.of` from `LocalInputs10.fdia : F2DiaLink` and `LocalInputs10.equiv : F2Equiv`):

* (M) `c0_rat`, `trans`: `c₀` is an `𝔽₂`-rational cusp and `Δ(p)` acts transitively on the `𝔽₂`-rational cusps
  (`02_notation.tex:14`: "`Δ(p)` acts simply transitively on each of these two sets. The rational cusps reduce to
  the `𝔽₂`-rational cusps of `X₁(p)_{𝔽₂}`");
* (M) `push_pt`: `π_* y = π(y)` with multiplicity `[𝔽₂(y) : 𝔽₂(π(y))] = 1` at an `𝔽₂`-rational point `y`
  (definition of `π_*` on closed points, `FIData.pushF`);
* (M) `img_H`: `π ∘ ⟨h⟩ = π` for `h ∈ H` (`X_H = X₁(p)/H`), with `H ⊆ Δ(p)` the subgroup of index `n` of the
  cyclic group `Δ(p)`, i.e. `h ∈ H ⇔ h^e ≡ 1 (mod p)`, `e = (p - 1)/n` (`Unify/FIParams.lean`: "index `n` in
  `Δ(p)`");
* (definition) `label`: `c_j = π(⟨r⟩^j c₀)` (`02_notation.tex:142`, "`c_k = h_k c₀` for elements `h_k ∈ Δ(p)`
  which are distinct modulo `H`", with `h_j = r^j`; `r` as in the docstrings of the identifications: `5` at `97`,
  `3` at `43`, `2` at `67`, `61`, `37`).

The group theory ("the `r^j h`, `j < n`, `h ∈ H`, cover `(ℤ/pℤ)^×`") is a kernel computation (`cover97` etc.,
`decide`), and the derivation is proved. The six `…S` structures are the identifications without `push_rat`;
`…S.toH` returns exactly the Stage 3 structure.

**Narrower variants.** `PushRatLinkG` replaces `img_H` by the invariance under the single automorphism `⟨r^n⟩`
(whose image generates `H`; `GenCover`, kernel: `gen97`, `gen67`, `gen61`), and `PushRatLink0` (the `H`-trivial keys
`37`, `43`, `(61, 22)`) has no condition on `π` beyond `push_pt` (`⟨r^n⟩ = ⟨-1⟩ = 1` by `F2Equiv.dia_neg`). Both are
formally weaker than `PushRatLink` (`PushRatLink.toG`, `PushRatLink.to0`), and `….toHG`, `….toH0` give the Stage 3
identifications from them. These are the recommended replacements.

**Formally weaker than `push_rat`?** No: `PushRatLink` has new data (`img`, `c₀`) and `c0_rat` asserts that an `𝔽₂`-rational cusp
exists, which `push_rat` does not. What is gained: `push_rat` was a statement about the free labelling `cuspH`;
now the labelling is *defined* as the images `π(⟨r⟩^j c₀)` (the convention of the jet identification `ident`),
and the remaining inputs are the paper's statements on cusps and `π` (each a standard fact about the actual
curves); the covering of the rational cusps of `X_H` by the `c_j` is proved.
-/

namespace Paper57.Stage4.Comp

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI
  Paper57.Stage2.Stab Paper57.Stage3.Unify Paper57.Stage3.Cert

variable {X : X1Model} {F : F2Model}

/-! ## The diamond facts at one prime (guarded) -/

/-- The diamond facts on `X₁(p)_{𝔽₂}` at one prime `p`, all guarded by `p ∤ a`: `⟨ab⟩ = ⟨a⟩⟨b⟩`, `⟨a⟩` depends
only on `a mod p`, and `⟨a⟩` preserves the kind of a closed point. -/
structure DiaAt (F : F2Model) (p : ℕ) : Prop where
  /-- (M) as `F2DiaLink.dia_one` at `p` -/
  dia_one : ∀ y : F.Pt p, F.dia 1 y = y
  /-- (M) as `F2DiaLink.dia_mul` at `p` -/
  dia_mul : ∀ (a b : ℕ) (y : F.Pt p), ¬ p ∣ a → ¬ p ∣ b → F.dia (a * b) y = F.dia a (F.dia b y)
  /-- (M) as `F2DiaLink.dia_mod` at `p`, guarded by `p ∤ a` -/
  dia_mod : ∀ (a : ℕ) (y : F.Pt p), ¬ p ∣ a → F.dia a y = F.dia (a % p) y
  /-- (M) as `F2Equiv.kind_dia` at `p` -/
  kind_dia : ∀ a, ¬ p ∣ a → ∀ y : F.Pt p, F.kind (F.dia a y) = F.kind y
  /-- (M) as `F2Equiv.dia_neg` at `p` -/
  dia_neg : ∀ y : F.Pt p, F.dia (p - 1) y = y

/-- `DiaAt` from the endpoint's `F2DiaLink` (`LocalInputs10.fdia`) and `F2Equiv` (`LocalInputs10.equiv`). -/
theorem DiaAt.of {H : HeckeF2 F} (hF : F2DiaLink F) (eqv : F2Equiv F H) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) : DiaAt F p :=
  ⟨fun y => hF.dia_one hp h5 y, fun a b y ha hb => hF.dia_mul hp h5 a b y ha hb, fun a y _ => hF.dia_mod hp h5 a y,
    fun a ha y => eqv.kind_dia hp h5 a ha y, fun y => eqv.dia_neg hp h5 y⟩

/-! ## The link -/

/-- (M) **The narrower link for `push_rat`** at the prime `p` and key `k`, for the labelling
`cuspH : Fin n → FD.Pt p k` of the rational cusps of `X_H`, `H ⊆ Δ(p)` of index `n` (`h ∈ H ⇔ h^e ≡ 1 mod p`,
`e = (p - 1)/n`), `c_j = π(⟨r⟩^j c₀)`. -/
structure PushRatLink (FD : FIData X F) (p k n e r : ℕ) (cuspH : Fin n → FD.Pt p k) : Type where
  /-- `π : X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points -/
  img : F.Pt p → FD.Pt p k
  /-- the reduction `c̄₀` of the fixed rational cusp `c₀` -/
  c0 : F.Pt p
  /-- (M) `c̄₀` is an `𝔽₂`-rational cusp (`02_notation.tex:14`: the rational cusps reduce to the `𝔽₂`-rational
  cusps) -/
  c0_rat : F.kind c0 = FKind.ratCusp
  /-- (M) `Δ(p)` acts transitively on the `𝔽₂`-rational cusps of `X₁(p)_{𝔽₂}` (`02_notation.tex:14`: `Δ(p)` acts
  simply transitively on the rational cusps, which reduce to the `𝔽₂`-rational cusps) -/
  trans : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∃ a, ¬ p ∣ a ∧ y = F.dia a c0
  /-- (M) at an `𝔽₂`-rational cusp `y`, `π_* y = π(y)` with multiplicity `[𝔽₂(y) : 𝔽₂(π(y))] = 1` (definition of
  `π_*` on closed points, `FIData.pushF`) -/
  push_pt : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → FD.pushF (k := k) y = {img y}
  /-- (M) `π ∘ ⟨h⟩ = π` on the `𝔽₂`-rational cusps for `h ∈ H` (`X_H = X₁(p)/H`, `H` the subgroup of index `n`
  of the cyclic group `Δ(p)`: `h^e ≡ 1 (mod p)`; `Unify/FIParams.lean`) -/
  img_H : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∀ h, ¬ p ∣ h → h ^ e % p = 1 →
    img (F.dia h y) = img y
  /-- (M, definition of the labelling, `02_notation.tex:142` with `h_j = r^j`) `c_j = π(⟨r⟩^j c̄₀)` -/
  label : ∀ j : Fin n, cuspH j = img (F.dia (r ^ (j : ℕ)) c0)

/-! ## The group theory (kernel) -/

/-- Every residue `0 < a < p` is `h r^j mod p` with `j < n` and `h^e ≡ 1 (mod p)`; the witness is
`h = a r^{p-1-j} mod p`. -/
def Cover (p n e r : ℕ) : Prop :=
  ∀ a < p, 0 < a → ∃ j < n,
    ((a * r ^ (p - 1 - j)) % p) ^ e % p = 1 ∧ (((a * r ^ (p - 1 - j)) % p) * r ^ j) % p = a

instance (p n e r : ℕ) : Decidable (Cover p n e r) := by unfold Cover; infer_instance

/-- (kernel) `97`, key `20`: `n = 8`, `#H = 6`, `e = 12`, `r = 5`. -/
theorem cover97 : Cover 97 8 12 5 := by decide +kernel
/-- (kernel) `67`, key `21`: `n = 11`, `#H = 3`, `e = 6`, `r = 2`. -/
theorem cover67 : Cover 67 11 6 2 := by decide +kernel
/-- (kernel) `61`, key `21`: `n = 15`, `#H = 2`, `e = 4`, `r = 2`. -/
theorem cover61 : Cover 61 15 4 2 := by decide +kernel
/-- (kernel) `37`, key `11`: `n = 18`, `H` trivial, `e = 2`, `r = 2`. -/
theorem cover37 : Cover 37 18 2 2 := by decide +kernel
/-- (kernel) `43`, key `16`: `n = 21`, `H` trivial, `e = 2`, `r = 3`. -/
theorem cover43 : Cover 43 21 2 3 := by decide +kernel
/-- (kernel) `61`, key `key61fi = 22`: `n = 30`, `H` trivial, `e = 2`, `r = 2`. -/
theorem cover61s : Cover 61 30 2 2 := by decide +kernel


/-! ## Other generators

If the archive's convention were `c_j = ⟨r⟩^{-j} c₀`, the link holds with `r⁻¹ mod p` in place of `r`; the covering
holds for these as well (`r⁻¹ = 39, 34, 31, 19, 29, 31`), and `push_rat_of` applies with any `r` satisfying `Cover`. -/

/-- (kernel) `5⁻¹ = 39` modulo `97`. -/
theorem cover97inv : Cover 97 8 12 39 := by decide +kernel
/-- (kernel) `2⁻¹ = 34` modulo `67`. -/
theorem cover67inv : Cover 67 11 6 34 := by decide +kernel
/-- (kernel) `2⁻¹ = 31` modulo `61`. -/
theorem cover61inv : Cover 61 15 4 31 := by decide +kernel
/-- (kernel) `2⁻¹ = 19` modulo `37`. -/
theorem cover37inv : Cover 37 18 2 19 := by decide +kernel
/-- (kernel) `3⁻¹ = 29` modulo `43`. -/
theorem cover43inv : Cover 43 21 2 29 := by decide +kernel
/-- (kernel) `2⁻¹ = 31` modulo `61` (`H` trivial). -/
theorem cover61sinv : Cover 61 30 2 31 := by decide +kernel

/-! ## The derivation -/

/-- **`push_rat` from `PushRatLink`**, the diamond facts at `p` and the covering of `(ℤ/pℤ)^×`. -/
theorem push_rat_of {FD : FIData X F} {p k n e r : ℕ} {cuspH : Fin n → FD.Pt p k}
    (L : PushRatLink FD p k n e r cuspH) (hD : DiaAt F p) (hp : p.Prime) (hcov : Cover p n e r) :
    ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∃ j, FD.pushF (k := k) y = {cuspH j} := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := L.trans y hy
  have hp0 : 0 < p := hp.pos
  have ha0 : 0 < a % p := Nat.pos_of_ne_zero fun h => ha (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨j, hj, hhe, hhr⟩ := hcov (a % p) (Nat.mod_lt _ hp0) ha0
  set h := (a % p * r ^ (p - 1 - j)) % p with hh
  have hnd : ¬ p ∣ h * r ^ j := by
    intro hdv
    have : (h * r ^ j) % p = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff dvd_rfl).mpr hdv)
      (Nat.mod_lt _ hp0)
    omega
  have hnh : ¬ p ∣ h := fun hd => hnd (Dvd.dvd.mul_right hd _)
  have hnr : ¬ p ∣ r ^ j := fun hd => hnd (Dvd.dvd.mul_left hd _)
  have e1 : F.dia a L.c0 = F.dia h (F.dia (r ^ j) L.c0) := by
    rw [hD.dia_mod a _ ha, ← hhr, ← hD.dia_mod _ _ hnd, hD.dia_mul _ _ _ hnh hnr]
  have hz : F.kind (F.dia (r ^ j) L.c0) = FKind.ratCusp := by
    rw [hD.kind_dia _ hnr]; exact L.c0_rat
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [L.push_pt _ hy, e1, L.img_H _ hz h hnh hhe, L.label ⟨j, hj⟩]

/-! ## Narrower links: one generator of `H`, and nothing at the `H`-trivial keys -/

/-- (M) `PushRatLink` with `img_H` replaced by the invariance under the single automorphism `⟨r^n⟩` (the image of
`r^n` generates `H`, the subgroup of index `n` of `Δ(p)`; `X_H = X₁(p)/⟨r^n⟩`). -/
structure PushRatLinkG (FD : FIData X F) (p k n r : ℕ) (cuspH : Fin n → FD.Pt p k) : Type where
  /-- `π : X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points -/
  img : F.Pt p → FD.Pt p k
  /-- the reduction `c̄₀` of the fixed rational cusp `c₀` -/
  c0 : F.Pt p
  /-- (M) as `PushRatLink.c0_rat` -/
  c0_rat : F.kind c0 = FKind.ratCusp
  /-- (M) as `PushRatLink.trans` -/
  trans : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∃ a, ¬ p ∣ a ∧ y = F.dia a c0
  /-- (M) as `PushRatLink.push_pt` -/
  push_pt : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → FD.pushF (k := k) y = {img y}
  /-- (M) `π ∘ ⟨r^n⟩ = π` on the `𝔽₂`-rational cusps (`X_H = X₁(p)/H`, `H` generated by the image of `r^n`) -/
  img_gen : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → img (F.dia (r ^ n) y) = img y
  /-- (M, definition of the labelling) as `PushRatLink.label` -/
  label : ∀ j : Fin n, cuspH j = img (F.dia (r ^ (j : ℕ)) c0)

/-- (M) `PushRatLink` at an `H`-trivial key (`X_H = X₁(p)`): no condition on `π` beyond `push_pt` (the invariance
under `H = {±1}` is `⟨-1⟩ = 1`, `F2Equiv.dia_neg`). -/
structure PushRatLink0 (FD : FIData X F) (p k n r : ℕ) (cuspH : Fin n → FD.Pt p k) : Type where
  /-- `π : X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points -/
  img : F.Pt p → FD.Pt p k
  /-- the reduction `c̄₀` of the fixed rational cusp `c₀` -/
  c0 : F.Pt p
  /-- (M) as `PushRatLink.c0_rat` -/
  c0_rat : F.kind c0 = FKind.ratCusp
  /-- (M) as `PushRatLink.trans` -/
  trans : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → ∃ a, ¬ p ∣ a ∧ y = F.dia a c0
  /-- (M) as `PushRatLink.push_pt` -/
  push_pt : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → FD.pushF (k := k) y = {img y}
  /-- (M, definition of the labelling) as `PushRatLink.label` -/
  label : ∀ j : Fin n, cuspH j = img (F.dia (r ^ (j : ℕ)) c0)

/-- `H̃ = {h : h^e ≡ 1}` is generated by `r^n` (so `img_gen` gives `img_H`). -/
def GenCover (p n e r : ℕ) : Prop := r % p ≠ 0 ∧ ∀ h < p, h ^ e % p = 1 → ∃ i < e, (r ^ n) ^ i % p = h

instance (p n e r : ℕ) : Decidable (GenCover p n e r) := by unfold GenCover; infer_instance

/-- (kernel) at `97`: `H̃ = ⟨5^8⟩`. -/
theorem gen97 : GenCover 97 8 12 5 := by decide +kernel
/-- (kernel) at `67`: `H̃ = ⟨2^11⟩`. -/
theorem gen67 : GenCover 67 11 6 2 := by decide +kernel
/-- (kernel) at `61`: `H̃ = ⟨2^15⟩ = ⟨11⟩`. -/
theorem gen61 : GenCover 61 15 4 2 := by decide +kernel

theorem img_iter {FD : FIData X F} {p k : ℕ} {img : F.Pt p → FD.Pt p k} (hD : DiaAt F p) (hp : p.Prime)
    {g : ℕ} (hg : ¬ p ∣ g) (hinv : ∀ y : F.Pt p, F.kind y = FKind.ratCusp → img (F.dia g y) = img y) :
    ∀ (i : ℕ) (y : F.Pt p), F.kind y = FKind.ratCusp →
      img (F.dia (g ^ i) y) = img y ∧ F.kind (F.dia (g ^ i) y) = FKind.ratCusp := by
  intro i
  induction i with
  | zero => intro y hy; rw [pow_zero, hD.dia_one]; exact ⟨rfl, hy⟩
  | succ i ih =>
    intro y hy
    have hgi : ¬ p ∣ g ^ i := fun hd => hg (hp.dvd_of_dvd_pow hd)
    have hz : F.kind (F.dia g y) = FKind.ratCusp := by rw [hD.kind_dia g hg]; exact hy
    rw [pow_succ, hD.dia_mul _ _ _ hgi hg]
    obtain ⟨h1, h2⟩ := ih _ hz
    exact ⟨h1.trans (hinv y hy), h2⟩

/-- `PushRatLink` from `PushRatLinkG`, the diamond facts and `GenCover`. -/
def PushRatLinkG.toLink {FD : FIData X F} {p k n e r : ℕ} {cuspH : Fin n → FD.Pt p k}
    (L : PushRatLinkG FD p k n r cuspH) (hD : DiaAt F p) (hp : p.Prime) (hgc : GenCover p n e r) :
    PushRatLink FD p k n e r cuspH where
  img := L.img
  c0 := L.c0
  c0_rat := L.c0_rat
  trans := L.trans
  push_pt := L.push_pt
  img_H := by
    intro y hy h hh he
    have hp0 := hp.pos
    have hr : ¬ p ∣ r := fun hd => hgc.1 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff dvd_rfl).mpr hd)
      (Nat.mod_lt _ hp0))
    have hrn : ¬ p ∣ r ^ n := fun hd => hr (hp.dvd_of_dvd_pow hd)
    have he' : (h % p) ^ e % p = 1 := by rw [← Nat.pow_mod]; exact he
    obtain ⟨i, -, hi⟩ := hgc.2 (h % p) (Nat.mod_lt _ hp0) he'
    have hri : ¬ p ∣ (r ^ n) ^ i := fun hd => hrn (hp.dvd_of_dvd_pow hd)
    have e1 : F.dia h y = F.dia ((r ^ n) ^ i) y := by
      rw [hD.dia_mod h y hh, ← hi, ← hD.dia_mod _ y hri]
    rw [e1]
    exact (img_iter hD hp hrn L.img_gen i y hy).1
  label := L.label

/-- `PushRatLinkG` from `PushRatLink0` at an `H`-trivial key, where `r^n ≡ -1 (mod p)`. -/
def PushRatLink0.toG {FD : FIData X F} {p k n r : ℕ} {cuspH : Fin n → FD.Pt p k}
    (L : PushRatLink0 FD p k n r cuspH) (hD : DiaAt F p) (hneg : r ^ n % p = p - 1) (hp : p.Prime) :
    PushRatLinkG FD p k n r cuspH where
  img := L.img
  c0 := L.c0
  c0_rat := L.c0_rat
  trans := L.trans
  push_pt := L.push_pt
  img_gen := by
    intro y _
    have hnd : ¬ p ∣ r ^ n := fun hd => by
      have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff dvd_rfl).mpr hd) (Nat.mod_lt _ hp.pos)
      have := hp.two_le; omega
    rw [hD.dia_mod _ y hnd, hneg, hD.dia_neg]
  label := L.label

/-- `PushRatLinkG` is formally weaker than `PushRatLink` (take `h = r^n` in `img_H`). -/
def PushRatLink.toG {FD : FIData X F} {p k n e r : ℕ} {cuspH : Fin n → FD.Pt p k}
    (L : PushRatLink FD p k n e r cuspH) (hr : ¬ p ∣ r ^ n) (he : (r ^ n) ^ e % p = 1) :
    PushRatLinkG FD p k n r cuspH :=
  { L with img_gen := fun y hy => L.img_H y hy (r ^ n) hr he }

/-- `PushRatLink0` is formally weaker than `PushRatLink` (a field is dropped). -/
def PushRatLink.to0 {FD : FIData X F} {p k n e r : ℕ} {cuspH : Fin n → FD.Pt p k}
    (L : PushRatLink FD p k n e r cuspH) : PushRatLink0 FD p k n r cuspH :=
  { L with }

/-- (kernel) at the `H`-trivial keys: `r^n ≡ -1` and `H̃ = {±1} = ⟨r^n⟩`. -/
theorem gen37 : GenCover 37 18 2 2 ∧ 2 ^ 18 % 37 = 37 - 1 := by decide +kernel
theorem gen43 : GenCover 43 21 2 3 ∧ 3 ^ 21 % 43 = 43 - 1 := by decide +kernel
theorem gen61s : GenCover 61 30 2 2 ∧ 2 ^ 30 % 61 = 61 - 1 := by decide +kernel

/-! ## The six identifications without `push_rat` -/

section Six

open Paper57.Stage3.Final2.IdentH Paper57.Stage3.Cert2 Paper57.Stage3.Cert3

/-- `Ident97H` without `push_rat` (the field `ident` copied verbatim with its category). -/
structure Ident97S (FD : FIData X F) (cuspH : Fin 8 → FD.Pt 97 20) : Prop where
  /-- (E/O)+(M) as `Final2.IdentH.Ident97H.ident` (the criterion of `[DKSS, Prop. 5.3]`; jets `F97.vec`) -/
  ident : ∀ m : Fin 8 → ℕ, ∑ k, m k = 20 → F97.Indep (ext8 m) → FD.FormalImm 97 20 (ratDivH cuspH m)

/-- **`Ident97H`** (exactly the Stage 3 type) from `Ident97S`, `PushRatLink` at `(97, 20)` and `DiaAt F 97`. -/
theorem Ident97S.toH {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20} (I : Ident97S FD cuspH)
    (L : PushRatLink FD 97 20 8 12 5 cuspH) (hD : DiaAt F 97) : Ident97H FD cuspH :=
  ⟨push_rat_of L hD (by norm_num) cover97, I.ident⟩

/-- `Ident67H` without `push_rat`. -/
structure Ident67S (FD : FIData X F) (cuspH : Fin 11 → FD.Pt 67 21) : Prop where
  /-- (E/O)+(M) as `Final2.IdentH.Ident67H.ident` -/
  ident : ∀ m : Fin 11 → ℕ, ∑ k, m k = 21 → F67.Indep (ext11 m) →
    FD.FormalImm 67 21 (ratDivH67 cuspH m)

/-- **`Ident67H`** from `Ident67S`, `PushRatLink` at `(67, 21)` and `DiaAt F 67`. -/
theorem Ident67S.toH {FD : FIData X F} {cuspH : Fin 11 → FD.Pt 67 21} (I : Ident67S FD cuspH)
    (L : PushRatLink FD 67 21 11 6 2 cuspH) (hD : DiaAt F 67) : Ident67H FD cuspH :=
  ⟨push_rat_of L hD (by norm_num) cover67, I.ident⟩

/-- `Ident61H` without `push_rat`. -/
structure Ident61S (FD : FIData X F) (cuspH : Fin 15 → FD.Pt 61 21) : Prop where
  /-- (E/O)+(M) as `Final2.IdentH.Ident61H.ident` -/
  ident : ∀ m : Fin 15 → ℕ, ∑ k, m k = 21 → F61.Indep (ext15 m) →
    FD.FormalImm 61 21 (ratDivH61 cuspH m)

/-- **`Ident61H`** from `Ident61S`, `PushRatLink` at `(61, 21)` and `DiaAt F 61`. -/
theorem Ident61S.toH {FD : FIData X F} {cuspH : Fin 15 → FD.Pt 61 21} (I : Ident61S FD cuspH)
    (L : PushRatLink FD 61 21 15 4 2 cuspH) (hD : DiaAt F 61) : Ident61H FD cuspH :=
  ⟨push_rat_of L hD (by norm_num) cover61, I.ident⟩

/-- `Ident37cH` without `push_rat`. -/
structure Ident37cS (FD : FIData X F) (cuspH : Fin 18 → FD.Pt 37 11) : Prop where
  /-- (E/O)+(M) as `Final2.IdentH.Ident37cH.ident` -/
  ident : ∀ m : Fin 18 → ℕ, ∑ k, m k = 11 → F37.Indep (ext18 m) →
    FD.FormalImm 37 11 (ratDivH37 cuspH m)

/-- **`Ident37cH`** from `Ident37cS`, `PushRatLink` at `(37, 11)` (`H` trivial) and `DiaAt F 37`. -/
theorem Ident37cS.toH {FD : FIData X F} {cuspH : Fin 18 → FD.Pt 37 11} (I : Ident37cS FD cuspH)
    (L : PushRatLink FD 37 11 18 2 2 cuspH) (hD : DiaAt F 37) : Ident37cH FD cuspH :=
  ⟨push_rat_of L hD (by norm_num) cover37, I.ident⟩

/-- `Cert2.Ident43cH` without `push_rat`. -/
structure Ident43cS (FD : FIData X F) (cuspH : Fin 21 → FD.Pt 43 16) : Prop where
  /-- (E/O)+(M) as `Cert2.Ident43cH.ident` -/
  ident : ∀ m : Fin 21 → ℕ, ∑ k, m k = 16 → G43.Indep (ext21 m) →
    FD.FormalImm 43 16 (ratDivH43 cuspH m)

/-- **`Cert2.Ident43cH`** from `Ident43cS`, `PushRatLink` at `(43, 16)` (`H` trivial, `r = 3`) and `DiaAt F 43`. -/
theorem Ident43cS.toH {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16} (I : Ident43cS FD cuspH)
    (L : PushRatLink FD 43 16 21 2 3 cuspH) (hD : DiaAt F 43) : Ident43cH FD cuspH :=
  ⟨push_rat_of L hD (by norm_num) cover43, I.ident⟩

/-- `Cert3.Ident61sH` without `push_rat`. -/
structure Ident61sS (FD : FIData X F) (cusp : Fin 30 → FD.Pt 61 key61fi) : Prop where
  /-- (E/O)+(M) as `Cert3.Ident61sH.ident` -/
  ident : ∀ m : Fin 30 → ℕ, ∑ k, m k = 22 → I61.IndepFull (ext30 m) →
    FD.FormalImm 61 key61fi (ratDiv61s cusp m)

/-- **`Cert3.Ident61sH`** from `Ident61sS`, `PushRatLink` at `(61, key61fi)` (`H` trivial) and `DiaAt F 61`. -/
theorem Ident61sS.toH {FD : FIData X F} {cusp : Fin 30 → FD.Pt 61 key61fi} (I : Ident61sS FD cusp)
    (L : PushRatLink FD 61 key61fi 30 2 2 cusp) (hD : DiaAt F 61) : Ident61sH FD cusp :=
  ⟨push_rat_of L hD (by norm_num) cover61s, I.ident⟩

/-! ### From the narrower links -/

theorem Ident97S.toHG {FD : FIData X F} {cuspH : Fin 8 → FD.Pt 97 20} (I : Ident97S FD cuspH)
    (L : PushRatLinkG FD 97 20 8 5 cuspH) (hD : DiaAt F 97) : Ident97H FD cuspH :=
  I.toH (L.toLink hD (by norm_num) gen97) hD

theorem Ident67S.toHG {FD : FIData X F} {cuspH : Fin 11 → FD.Pt 67 21} (I : Ident67S FD cuspH)
    (L : PushRatLinkG FD 67 21 11 2 cuspH) (hD : DiaAt F 67) : Ident67H FD cuspH :=
  I.toH (L.toLink hD (by norm_num) gen67) hD

theorem Ident61S.toHG {FD : FIData X F} {cuspH : Fin 15 → FD.Pt 61 21} (I : Ident61S FD cuspH)
    (L : PushRatLinkG FD 61 21 15 2 cuspH) (hD : DiaAt F 61) : Ident61H FD cuspH :=
  I.toH (L.toLink hD (by norm_num) gen61) hD

theorem Ident37cS.toH0 {FD : FIData X F} {cuspH : Fin 18 → FD.Pt 37 11} (I : Ident37cS FD cuspH)
    (L : PushRatLink0 FD 37 11 18 2 cuspH) (hD : DiaAt F 37) : Ident37cH FD cuspH :=
  I.toH ((L.toG hD gen37.2 (by norm_num)).toLink hD (by norm_num) gen37.1) hD

theorem Ident43cS.toH0 {FD : FIData X F} {cuspH : Fin 21 → FD.Pt 43 16} (I : Ident43cS FD cuspH)
    (L : PushRatLink0 FD 43 16 21 3 cuspH) (hD : DiaAt F 43) : Ident43cH FD cuspH :=
  I.toH ((L.toG hD gen43.2 (by norm_num)).toLink hD (by norm_num) gen43.1) hD

theorem Ident61sS.toH0 {FD : FIData X F} {cusp : Fin 30 → FD.Pt 61 key61fi} (I : Ident61sS FD cusp)
    (L : PushRatLink0 FD 61 key61fi 30 2 cusp) (hD : DiaAt F 61) : Ident61sH FD cusp :=
  I.toH ((L.toG hD gen61s.2 (by norm_num)).toLink hD (by norm_num) gen61s.1) hD

end Six

end Paper57.Stage4.Comp
