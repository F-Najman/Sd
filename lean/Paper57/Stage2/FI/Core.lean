import Paper57.Stage2.Stab.Local3
import Paper57.Stage2.FI.Table

/-!
# Paper 57, Stage 2, track A4: `lem:fi` b) and the formal-immersion cases

Paper: `sections/02_notation.tex`, subsection "Formal immersions" (`f_{t,d}`, the cotangent
criterion at sums of rational cusps, `lem:fi`, the paragraph after it); `sections/05_local.tex`,
`prop:cusps` (last paragraph of the proof); `sections/06_exceptions.tex`, `prop:37` (last case),
`prop:43` (last case).

Categories: (E) external theorem, (O) original theory of the paper, (M) model comparison,
(F) finite computational evidence.

* `FIData X F` (abstract data): for a prime `p` and a key `k` (one formal-immersion computation of
  `Table.lean`) the curve `X_H` (`H ⊆ Δ(p)` and `t` of that computation) over `ℚ` (closed points,
  cusps) and over `𝔽₂` (closed points), the specialisation of closed points, the push-forward
  `π_*` along `π : X₁(p) → X_H` on closed points over `ℚ` and over `𝔽₂`, the predicate
  `FormalImm p k x̄` ("`f_{t,deg x̄}` is a formal immersion at `x̄`"), and `J_H(ℚ)`, `t`, the
  reduction on `t(J_H(ℚ))` for the premise of `lem:fi` b).
* `FILink` (M): reduction commutes with `π_*`; `π_* x ≠ 0`; `π` maps cusps to cusps and
  non-cusps to non-cusps.
* `LemFIb` (E/O): `lem:fi` b) (`[DKSS, Lemma 4.2]` generalised, with its premise `Premise`).
* `FIMono` (O): the remark after `lem:fi` (formal immersion at `x̄` ⇒ at every `x̄' ≤ x̄`).
* `FIRecords` (F): the computations of `Table.lean`; `Lift37`, `Lift43` ((F) + (M)): the explicit
  points behind the second `O₁₀` orbit at `37` and `O₁₄` at `43`.
* Proved: `fi_exclusion` (the common argument), `propCuspsFI_of`, `prop43Rest_of`,
  `prop37Rest2_of`, and `LocalInputs5.toLocalInputs4`.
-/

namespace Paper57.Stage2.FI

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab

/-! ## The data -/

/-- Abstract data for the curves `X_H` of the formal-immersion arguments (`lem:fi`). For a prime
`p` and a key `k` (an entry of `cuspTable` or `knownTable`: the subgroup `H ⊆ Δ(p)`, with `X_H` of
positive genus, and the tuple `t` of endomorphisms of `J_H` of that computation; for keys not in
the tables the data are junk, never used): -/
structure FIData (X : X1Model) (F : F2Model) : Type 1 where
  /-- closed points of `X_H` over `ℚ` -/
  Cl : ℕ → ℕ → Type
  /-- `z` is a cusp of `X_H` -/
  IsCusp : {p k : ℕ} → Cl p k → Prop
  /-- closed points of `(X_H)_{𝔽₂}` -/
  Pt : ℕ → ℕ → Type
  /-- the specialisation of a closed point of `X_H` (an effective divisor on `(X_H)_{𝔽₂}`) -/
  red : {p k : ℕ} → Cl p k → Multiset (Pt p k)
  /-- `π_* x` for a closed point `x` of `X₁(p)` over `ℚ` (`π : X₁(p) → X_H`): the image `π(x)`
  with multiplicity `[ℚ(x) : ℚ(π(x))]` -/
  push : {p k : ℕ} → X.Cl p → Multiset (Cl p k)
  /-- `π_* y` for a closed point `y` of `X₁(p)_{𝔽₂}` -/
  pushF : {p k : ℕ} → F.Pt p → Multiset (Pt p k)
  /-- `f_{t,d}` (`d = deg x̄`, `t` of the key `k`) is a formal immersion at the effective divisor
  `x̄ ∈ X_H^{(d)}(𝔽₂)`: the restriction map `∑ t_i^* H⁰(J_{𝔽₂}, Ω¹) → H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)` is
  surjective -/
  FormalImm : (p k : ℕ) → Multiset (Pt p k) → Prop
  /-- `Pic(X_H)` over `ℚ` -/
  Pic : ℕ → ℕ → Type
  [grpPic : ∀ p k, AddCommGroup (Pic p k)]
  /-- the degree on `Pic(X_H)` (so `J_H(ℚ)` is its kernel) -/
  pdeg : (p k : ℕ) → Pic p k →+ ℤ
  /-- `J_H^ν(ℚ)` (the target of `t`) -/
  Tgt : ℕ → ℕ → Type
  [grpTgt : ∀ p k, AddCommGroup (Tgt p k)]
  /-- the tuple `t : J_H → J_H^ν` of the key `k` -/
  t : (p k : ℕ) → Pic p k →+ Tgt p k
  /-- `J_H^ν(𝔽₂)` -/
  TgtF : ℕ → ℕ → Type
  [grpTgtF : ∀ p k, AddCommGroup (TgtF p k)]
  /-- reduction modulo `2` on `J_H^ν(ℚ)` -/
  redT : (p k : ℕ) → Tgt p k →+ TgtF p k

attribute [instance] FIData.grpPic FIData.grpTgt FIData.grpTgtF

namespace FIData

variable {X : X1Model} {F : F2Model} (FD : FIData X F)

/-- `J_H(ℚ)`: the classes of degree `0`. -/
def J (p k : ℕ) : Set (FD.Pic p k) := {c | FD.pdeg p k c = 0}

/-- The premise of `lem:fi` b): `t(J_H(ℚ))` is finite and reduction modulo `2` is injective on
it. -/
def Premise (p k : ℕ) : Prop :=
  (FD.t p k '' FD.J p k).Finite ∧ Set.InjOn (FD.redT p k) (FD.t p k '' FD.J p k)

/-- `π_*` on effective divisors of `X₁(p)` over `ℚ`. -/
def pushD {p : ℕ} (k : ℕ) (D : Multiset (X.Cl p)) : Multiset (FD.Cl p k) :=
  D.bind fun x => FD.push (k := k) x

/-- `π_*` on effective divisors of `X₁(p)_{𝔽₂}`. -/
def pushFD {p : ℕ} (k : ℕ) (Z : Multiset (F.Pt p)) : Multiset (FD.Pt p k) :=
  Z.bind fun y => FD.pushF (k := k) y

/-- The reduction of an effective divisor of `X_H` over `ℚ`. -/
def redD {p k : ℕ} (D : Multiset (FD.Cl p k)) : Multiset (FD.Pt p k) := D.bind FD.red

end FIData

/-- (M) The facts about `X_H`, `π` and the specialisation used below, for primes `p ≥ 5` (the
smooth proper model of `X_H` over `ℤ_{(2)}`, `π` a finite morphism over `ℤ_{(2)}`). -/
structure FILink {X : X1Model} {F : F2Model} (FD : FIData X F) (R : RedModel X F) : Prop where
  /-- (M) specialisation commutes with `π_*`: `red(π_* x) = π_*(x̄)` -/
  red_push : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (k : ℕ) (x : X.Cl p),
    FD.redD (FD.push (k := k) x) = FD.pushFD k (R.red x)
  /-- (M) `π_* x ≠ 0` (it has degree `[ℚ(x) : ℚ] > 0`) -/
  push_ne : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (k : ℕ) (x : X.Cl p), FD.push (k := k) x ≠ 0
  /-- (M) `π` maps cusps to cusps -/
  push_cusp : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (k : ℕ) (x : X.Cl p), X.IsCusp x →
    ∀ z ∈ FD.push (k := k) x, FD.IsCusp z
  /-- (M) `π` maps non-cuspidal points to non-cuspidal points (the cusps of `X_H` are the images of
  the cusps of `X₁(p)`) -/
  push_noncusp : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (k : ℕ) (x : X.Cl p), ¬ X.IsCusp x →
    ∀ z ∈ FD.push (k := k) x, ¬ FD.IsCusp z

/-- (E/O) **`lem:fi` b)** (`[DKSS, Lemma 4.2]` generalised: part a) carries over verbatim; b)
follows from a) as in `[DKSS, Corollaries 4.3 and 4.4, Lemma 8.2]`): if `f_{t,d}` is a formal
immersion at `x̄ ∈ X_H^{(d)}(𝔽₂)`, `t(J_H(ℚ))` is finite and reduction modulo `2` is injective on
it, then two effective divisors over `ℚ` (points of `X_H^{(d)}(ℚ)`) that both reduce to `x̄` are
equal. -/
def LemFIb {X : X1Model} {F : F2Model} (FD : FIData X F) : Prop :=
  ∀ {p k : ℕ}, p.Prime → 5 ≤ p → FD.Premise p k → ∀ xbar : Multiset (FD.Pt p k),
    FD.FormalImm p k xbar → ∀ D₁ D₂ : Multiset (FD.Cl p k),
      FD.redD D₁ = xbar → FD.redD D₂ = xbar → D₁ = D₂

/-- (O) The remark after `lem:fi`: if `f_{t,d}` is a formal immersion at `x̄`, then `f_{t,d'}` is a
formal immersion at every effective `x̄' ≤ x̄` of degree `d'` (the restriction to `x̄'` factors
through the restriction to `x̄`, and `H⁰(Ω¹ ⊗ 𝒪_x̄) → H⁰(Ω¹ ⊗ 𝒪_x̄')` is surjective). -/
def FIMono {X : X1Model} {F : F2Model} (FD : FIData X F) : Prop :=
  ∀ {p k : ℕ} (x x' : Multiset (FD.Pt p k)), FD.FormalImm p k x → x' ≤ x → FD.FormalImm p k x'

/-! ## The common argument -/

section Common

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

theorem redD_pushD (FD : FIData X F) (hL : FILink FD R) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (k : ℕ) (D : Multiset (X.Cl p)) :
    FD.redD (FD.pushD k D) = FD.pushFD k (D.bind R.red) := by
  unfold FIData.redD FIData.pushD FIData.pushFD
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  congr 1
  funext x
  exact hL.red_push hp h5 k x

/-- **The argument of `lem:fi` b) for a trace divisor** (the last paragraph of the proof of
`prop:cusps`, the last cases of `prop:37` and `prop:43`): if the reduction `D̄` of the trace divisor
of a witness is also the reduction of an effective divisor `E'` of `X₁(p)` containing a cusp, and
`f_{t,d}` is a formal immersion at `π_* D̄` on `X_H` (with the premise of `lem:fi` b)), then
`π_* D = π_* E'` by `lem:fi` b), which is impossible as `D` has no cusps in its support. -/
theorem fi_exclusion (FD : FIData X F) (hL : FILink FD R) (fib : LemFIb FD) (hX : X1Link X)
    {p k d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hpre : FD.Premise p k) (w : PointOfOrder d p)
    (E' : Multiset (X.Cl p)) {c : X.Cl p} (hc : c ∈ E') (hcusp : X.IsCusp c)
    (hred : E'.bind R.red = R.Dbar w)
    (hfi : FD.FormalImm p k (FD.pushFD k (R.Dbar w))) : False := by
  have h1 : FD.redD (FD.pushD k (X.trace w)) = FD.pushFD k (R.Dbar w) :=
    redD_pushD FD hL hp h5 k (X.trace w)
  have h2 : FD.redD (FD.pushD k E') = FD.pushFD k (R.Dbar w) := by
    rw [redD_pushD FD hL hp h5 k E', hred]
  have heq := fib hp h5 hpre _ hfi _ _ h1 h2
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hL.push_ne hp h5 k c)
  have hzE : z ∈ FD.pushD k E' := Multiset.mem_bind.mpr ⟨c, hc, hz⟩
  rw [← heq] at hzE
  obtain ⟨x, hx, hzx⟩ := Multiset.mem_bind.mp hzE
  exact hL.push_noncusp hp h5 k x (hX.trace_not_cusp w x hx) z hzx
    (hL.push_cusp hp h5 k c hcusp z hz)

/-- The known-divisor case: `Z = {y}` with `y = s̄` for a non-cuspidal closed point `s`, `C' ≠ 0`,
and `f_{t,d}` a formal immersion at `π_*(Z + C')`: then `D` and `s + C` (`C` the rational lift of
`C'`) both reduce to `Z + C'`, so `π_* D = π_*(s + C)` (`lem:fi` b)), impossible. -/
theorem fi_known (FD : FIData X F) (hL : FILink FD R) (fib : LemFIb FD) (hX : X1Link X)
    {RC : RatCusps X} {p k d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hRC : RatCuspLink RC R p)
    (hpre : FD.Premise p k) (w : PointOfOrder d p) {y : F.Pt p} (hZ : R.Zfull w = {y})
    {s : X.Cl p} (hs : R.red s = {y}) (hC : R.Cprime w ≠ 0)
    (hfi : FD.FormalImm p k (FD.pushFD k ({y} + R.Cprime w))) : False := by
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Cprime w)
    (fun z hz => (Multiset.mem_filter.mp hz).2)
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hC (by rw [← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  have hD : R.Dbar w = {y} + R.Cprime w := by rw [R.Dbar_eq, hZ]
  refine fi_exclusion FD hL fib hX hp h5 hpre w (s ::ₘ C) (Multiset.mem_cons_of_mem hc)
    (hRC.rat_cusp c (hCrat c hc)) ?_ (by rw [hD]; exact hfi)
  rw [Multiset.cons_bind, hs, hCred, hD]

end Common

/-! ## `prop:37`, last case (pilot) -/

/-- (F) + (M) The explicit points behind the second orbit of `O₁₀` at `37` (`audit11/decic37.m`,
`audit11/decic37.log`): each `y` of that orbit has degree `10` and is the reduction `s̄` of a
non-cuspidal closed point `s` of `X₁(37)` (the closed point of degree `10` of the trace of the
point of order `37` of Section 3, or of one of its images under `Δ(37)`). -/
def Lift37 (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O10b_37, F.deg y = 10 ∧ ∃ s : X.Cl 37, ¬ X.IsCusp s ∧ R.red s = {y}

/-- (F) The computation at `37` (`knownTable`, key `key37`; `audit11/decic37.log` line 5,
`AUDIT37_DECIC_PLUS_CUSP_COMPLETE all18cusps=true … rank11=true`; the paper: "for `t = ⟨2⟩ - 1`
the map `f_{t,11}` is a formal immersion at `Z + c̄₁` for each of the `18` rational cusps `c₁`"),
for every `y` of the second orbit of `O₁₀` (the archive computes at `Z = S̄`; the other points of the
orbit are its images under `Δ(37)`, which commutes with `t` and permutes the rational cusps: that
step (M) is folded into this record). `X_H = X₁(37)` here. -/
def FI37 {X : X1Model} {F : F2Model} (FD : FIData X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O10b_37, ∀ C' : Multiset (F.Pt 37), (∀ c ∈ C', F.kind c = FKind.ratCusp) →
    F.divDeg C' = 1 → FD.FormalImm 37 key37 (FD.pushFD key37 ({y} + C'))

/-- **The second part of `Prop37Rest`** (`prop:37`, last case): for `d = 11`, `Z` is not in the
second orbit of `O₁₀`. From `lem:fi` b) (`LemFIb`), its premise at `key37` ((E): `t = ⟨2⟩ - 1`,
`tJ₁(37)(ℚ)` finite by `lem:finite`, reduction injective by `lem:torsion` d)), the record `FI37`,
the explicit points `Lift37`, and the models. -/
theorem prop37Rest2_of {X : X1Model} {F : F2Model} {R : RedModel X F} (S : StabInputs X F R)
    (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) (FD : FIData X F) (hL : FILink FD R)
    (fib : LemFIb FD) (hpre : FD.Premise 37 key37) (rec : FI37 FD E) (lift : Lift37 X F R E) :
    ∀ w : PointOfOrder 11 37,
      ¬ IsOne (toLocalModel X F R E).O10b_37 ((toLocalModel X F R E).Z w) := by
  intro w h
  have hp : (37 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 37 := by norm_num
  have hRC := S.ratCusp 37 hp h5
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
  obtain ⟨hy10, s, -, hs⟩ := lift _ hy
  have hc : F.divDeg (R.Cprime w) = 1 := by
    have h1 := Cprime_deg hX hR w
    rw [hZ, divDeg_one, hy10] at h1
    omega
  have hC : R.Cprime w ≠ 0 := by
    rintro h0
    rw [h0] at hc
    simp [F2Model.divDeg] at hc
  exact fi_known FD hL fib hX hp h5 hRC hpre w hZ hs hC
    (rec _ hy _ (fun z hz => (Multiset.mem_filter.mp hz).2) hc)

/-! ## `prop:cusps`, the formal-immersion cases -/

section Cusps

variable {X : X1Model} {F : F2Model} {R : RedModel X F}

/-- (F) The records of `cuspTable`: for each entry `r`, `f_{t,r.deg}` on `X_H` (`H`, `t` of the
entry) is a formal immersion at every sum of rational cusps of degree `r.deg`, i.e. at `π_* C'` for
every effective divisor `C'` of degree `r.deg` of `X₁(p)_{𝔽₂}` supported on the `𝔽₂`-rational
cusps (`π_* C'` is the sum `∑ d_k c_k` of the paper, `c_k = h_k c₀`). Provenance: the `file` and
`entry` fields of `cuspTable` (generated by `scripts/stage2/fi/gen_table.py`). The archive checks
the normalized multiplicity vectors (the largest multiplicity at `c₀`, e.g. `expected(ind, 11)` in
`audit11/audit_fi.py`, `normalized_tuples_cap6` in `formal_immersion.json`); the step to all vectors
(`Δ(p)` commutes with `t` and permutes the rational cusps, (M)) is folded into this record. -/
def FICusps (FD : FIData X F) : Prop :=
  ∀ r ∈ cuspTable, ∀ C' : Multiset (F.Pt r.p), (∀ c ∈ C', F.kind c = FKind.ratCusp) →
    F.divDeg C' = r.deg → FD.FormalImm r.p r.key (FD.pushFD r.key C')

/-- (finite, kernel) The primes of `cuspTable` are primes `≥ 5`. -/
theorem cuspTable_prime : ∀ r ∈ cuspTable, r.p.Prime ∧ 5 ≤ r.p := by decide

/-- (finite, kernel) The remark after `lem:fi` ("a computation in degree `d` covers all the
cuspidal reductions in smaller degrees"): every pair of `PropCuspsFI` other than `(22, 61)` has an
entry of `cuspTable` at the same prime in degree `≥ d`. -/
theorem cusp_cover : ∀ d < 23, ∀ p ∈ localPrimes d,
    (p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ (p = 97 ∧ (d = 16 ∨ d = 20))) → ¬ (d = 22 ∧ p = 61) →
      ∃ r ∈ cuspTable, r.p = p ∧ d ≤ r.deg := by
  decide

theorem pushFD_add (FD : FIData X F) {p : ℕ} (k : ℕ) (Z₁ Z₂ : Multiset (F.Pt p)) :
    FD.pushFD k (Z₁ + Z₂) = FD.pushFD k Z₁ + FD.pushFD k Z₂ := by
  unfold FIData.pushFD; exact Multiset.add_bind _ _ _

/-- An `𝔽₂`-rational cusp has degree `1` (it is the reduction of a rational cusp). -/
theorem ratCusp_deg {RC : RatCusps X} {p : ℕ} (hRC : RatCuspLink RC R p) (hR : RedLinkAt R p)
    {y : F.Pt p} (hy : F.kind y = FKind.ratCusp) : F.deg y = 1 := by
  obtain ⟨c, hc, hcy⟩ := hRC.lift y hy
  have := hR.red_deg c
  rw [hcy, divDeg_one, hRC.rat_deg c hc] at this
  exact this

/-- The case `Z = 0` at one entry `r` of `cuspTable` with `d ≤ r.deg` (padding: `C'' = C' +
(r.deg - d) c̄₀` has degree `r.deg` and `C' ≤ C''`). -/
theorem fi_cusps (FD : FIData X F) (hL : FILink FD R) (fib : LemFIb FD) (mono : FIMono FD)
    (hX : X1Link X) (hR : RedLink R) {RC : RatCusps X} {r : FIEntry} (hr : r ∈ cuspTable)
    (hRC : RatCuspLink RC R r.p) (hpre : FD.Premise r.p r.key) (rec : FICusps FD) {d : ℕ}
    (hd0 : 0 < d) (hd : d ≤ r.deg) (w : PointOfOrder d r.p) (h0 : R.Zfull w = 0) : False := by
  obtain ⟨hp, h5⟩ := cuspTable_prime r hr
  have hRa := RedLink.toAt hR r.p
  have hD : R.Dbar w = R.Cprime w := by rw [R.Dbar_eq, h0, zero_add]
  have hrat : ∀ c ∈ R.Cprime w, F.kind c = FKind.ratCusp :=
    fun z hz => (Multiset.mem_filter.mp hz).2
  have hdeg : F.divDeg (R.Cprime w) = d := by
    have h1 := Cprime_deg hX hR w
    rw [h0] at h1
    simpa [F2Model.divDeg] using h1
  have hne : R.Cprime w ≠ 0 := by
    rintro h
    rw [h] at hdeg
    simp [F2Model.divDeg] at hdeg
    omega
  obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hne
  set C'' := R.Cprime w + Multiset.replicate (r.deg - d) c₀ with hC''
  have hrat'' : ∀ c ∈ C'', F.kind c = FKind.ratCusp := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact hrat c h
    · rw [Multiset.eq_of_mem_replicate h]; exact hrat c₀ hc₀
  have hdeg'' : F.divDeg C'' = r.deg := by
    rw [hC'', F2Model.divDeg_add, hdeg]
    simp only [F2Model.divDeg, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul,
      ratCusp_deg hRC hRa (hrat c₀ hc₀)]
    omega
  have hfi'' := rec r hr C'' hrat'' hdeg''
  have hfi : FD.FormalImm r.p r.key (FD.pushFD r.key (R.Dbar w)) := by
    refine mono _ _ hfi'' ?_
    rw [hD, hC'', pushFD_add]
    exact Multiset.le_add_right _ _
  obtain ⟨C, hCrat, hCred⟩ := exists_lift hRC (R.Dbar w) (by rw [hD]; exact hrat)
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hD, ← hCred]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC0
  exact fi_exclusion FD hL fib hX hp h5 hpre w C hc (hRC.rat_cusp c (hCrat c hc)) hCred hfi

/-- **The field `prop_cusps_fi` of `LocalInputs3`/`LocalInputs4`** (`PropCuspsFI`, the
formal-immersion part of `prop:cusps`), from `lem:fi` b) (`LemFIb`, E/O), the remark after it
(`FIMono`, O), the premise at the entries of `cuspTable` ((E): `lem:finite`, `lem:torsion` b)/d)),
the records `FICusps` (F), the models (M, `FILink`, `StabInputs.ratCusp`), and the residual pair
`(22, 61)` (`cusps61_22`). -/
theorem propCuspsFI_of (S : StabInputs X F R) (E : ExcSets F) (hX : X1Link X) (hR : RedLink R)
    (FD : FIData X F) (hL : FILink FD R) (fib : LemFIb FD) (mono : FIMono FD)
    (hpre : ∀ r ∈ cuspTable, FD.Premise r.p r.key) (rec : FICusps FD)
    (cusps61_22 : ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0) :
    PropCuspsFI X F R E := by
  intro d p hl hp w hZ
  have h0 : R.Zfull w = 0 := Zfull_eq_zero w hZ
  have hb := isLocal_bounds hl
  by_cases h61 : d = 22 ∧ p = 61
  · obtain ⟨rfl, rfl⟩ := h61
    exact cusps61_22 w hZ
  obtain ⟨r, hr, hrp, hrd⟩ := cusp_cover d (by omega) p hl hp h61
  subst hrp
  obtain ⟨hpr, h5⟩ := cuspTable_prime r hr
  exact fi_cusps FD hL fib mono hX hR hr (S.ratCusp r.p hpr h5) (hpre r hr) rec (by omega) hrd w h0

end Cusps

/-! ## `prop:43`, last case -/

/-- (F) + (M) The explicit points behind `O₁₄` at `43` (`degree16/lift43_14.m`,
`degree16/lift43_14.log` line 2, `S16_KNOWN43_DEGREE14_LIFT_MATCH_COMPLETE`): each `y ∈ O₁₄` has
degree `14` and is the reduction `s̄` of a non-cuspidal closed point `s` of `X₁(43)` (the closed
point of degree `14` of the trace of the explicit point of degree `14` from van Hoeij's tables, or of
one of its images under `Δ(43)`). -/
def Lift43 (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O14_43, F.deg y = 14 ∧ ∃ s : X.Cl 43, ¬ X.IsCusp s ∧ R.red s = {y}

/-- (F) The computation at `43` (`knownTable`, key `key43`; `degree16/auxiliary_verified.json`,
`known43_cusp_patterns = 231`, from `degree16/known43_cot.m`; the paper: "`f_{t,16}` is a formal
immersion at all the `231` divisors `Z + C'`, with `t` combining several maps `α A_q`,
`q ∈ {3, 5, 7}`"), for every `y ∈ O₁₄` (computed at `Z = S̄`; the other points are images under
`Δ(43)`, which commutes with `t` and permutes the rational cusps: that (M) step is folded into
this record). -/
def FI43 {X : X1Model} {F : F2Model} (FD : FIData X F) (E : ExcSets F) : Prop :=
  ∀ y ∈ E.O14_43, ∀ C' : Multiset (F.Pt 43), (∀ c ∈ C', F.kind c = FKind.ratCusp) →
    F.divDeg C' = 2 → FD.FormalImm 43 key43 (FD.pushFD key43 ({y} + C'))

/-- **The field `prop_43_rest` of `LocalInputs3`/`LocalInputs4`** (`Prop43Rest`, `prop:43` last
case: `d = 16`, `Z ∉ O₁₄`), from `lem:fi` b), its premise at `key43` ((E): `α A_q` with
`α J₁(43)(ℚ)` finite, `lem:finite`, `lem:torsion` b)), the record `FI43`, the explicit points
`Lift43` and the models. -/
theorem prop43Rest_of {X : X1Model} {F : F2Model} {R : RedModel X F} (S : StabInputs X F R)
    (E : ExcSets F) (hX : X1Link X) (hR : RedLink R) (FD : FIData X F) (hL : FILink FD R)
    (fib : LemFIb FD) (hpre : FD.Premise 43 key43) (rec : FI43 FD E) (lift : Lift43 X F R E) :
    Prop43Rest X F R E := by
  intro w h
  have hp : (43 : ℕ).Prime := by norm_num
  have h5 : 5 ≤ 43 := by norm_num
  have hRC := S.ratCusp 43 hp h5
  obtain ⟨y, hy, hZ⟩ := Zfull_of_isOne w h
  obtain ⟨hy14, s, -, hs⟩ := lift _ hy
  have hc : F.divDeg (R.Cprime w) = 2 := by
    have h1 := Cprime_deg hX hR w
    rw [hZ, divDeg_one, hy14] at h1
    omega
  have hC : R.Cprime w ≠ 0 := by
    rintro h0
    rw [h0] at hc
    simp [F2Model.divDeg] at hc
  exact fi_known FD hL fib hX hp h5 hRC hpre w hZ hs hC
    (rec _ hy _ (fun z hz => (Multiset.mem_filter.mp hz).2) hc)

/-! ## `FIInputs` -/

/-- The inputs of the formal-immersion arguments (`lem:fi` b), `prop:cusps` last paragraph,
`prop:37` last case, `prop:43` last case), over the shared models `X`, `F`, `R` and A's exceptional
sets `E`. Categories: (E) external theorem, (O) original theory of the paper, (M) model
comparison, (F) finite computational evidence. -/
structure FIInputs (X : X1Model) (F : F2Model) (R : RedModel X F) (E : ExcSets F) : Type 1 where
  /-- Abstract data: the curves `X_H`, `π_*`, the specialisation, `FormalImm`, `J_H`, `t`. -/
  FD : FIData X F
  /-- (M) specialisation commutes with `π_*`; `π` respects cusps and non-cusps. -/
  link : FILink FD R
  /-- (E/O) `lem:fi` b) (`[DKSS, Lemma 4.2]` generalised, `[DKSS, Corollaries 4.3, 4.4,
  Lemma 8.2]`). -/
  fib : LemFIb FD
  /-- (O) the remark after `lem:fi` (formal immersion at `x̄` ⇒ at every `x̄' ≤ x̄`). -/
  mono : FIMono FD
  /-- (E) the premise of `lem:fi` b) at the entries of `cuspTable`: `t = α A_q` with `α J_H(ℚ)`
  finite (`lem:finite`) and `q ≠ p` odd (or `q = 2`, `#H` odd), so `t(J_H(ℚ)) = 0` by
  `lem:torsion` b) (the paragraph after `lem:fi`). -/
  premise_cusps : ∀ r ∈ cuspTable, FD.Premise r.p r.key
  /-- (E) the premise at `key37`: `t = ⟨2⟩ - 1`, `tJ₁(37)(ℚ)` finite (`lem:finite`, `37` not
  strange), reduction injective on it (`lem:torsion` d)). -/
  premise37 : FD.Premise 37 key37
  /-- (E) the premise at `key43`: `t` combines maps `α A_q`, `q ∈ {3, 5, 7}`, with `α J₁(43)(ℚ)`
  finite (`lem:finite`), so `t(J₁(43)(ℚ)) = 0` (`lem:torsion` b)). -/
  premise43 : FD.Premise 43 key43
  /-- (F) the rational-cusp records of `cuspTable` (`formal_immersion.json`, `check_fi.log`,
  `audit11/fi_batch.log`). -/
  cusps : FICusps FD
  /-- (F) the record at `37` (`audit11/decic37.log`, `knownTable`). -/
  fi37 : FI37 FD E
  /-- (F) the record at `43` (`degree16/auxiliary_verified.json`, `knownTable`). -/
  fi43 : FI43 FD E
  /-- (F) + (M) the explicit points behind the second `O₁₀` orbit at `37`. -/
  lift37 : Lift37 X F R E
  /-- (F) + (M) the explicit points behind `O₁₄` at `43`. -/
  lift43 : Lift43 X F R E
  /-- (O; `lem:relD`, (F) `degree22/check_relative_all.log` line 12, `full_cusps61_sharp PASS`)
  residual: `Z ≠ 0` for `(d, p) = (22, 61)`. The archive has no formal-immersion entry at `61` in
  degree `22` (`degree22/formal_immersion.json` has only `73`), so this pair of `PropCuspsFI` is not
  covered by `cuspTable` (UNVERIFIED that the relative check is a formal immersion; the paper's
  proof of `prop:cusps` attributes it to `formal_immersion.json`). -/
  cusps61_22 : ∀ w : PointOfOrder 22 61, (toLocalModel X F R E).Z w ≠ 0

namespace FIInputs

variable {X : X1Model} {F : F2Model} {R : RedModel X F} {E : ExcSets F}

/-- `PropCuspsFI` from `FIInputs` (and `StabInputs` for the rational cusps). -/
theorem propCuspsFI (I : FIInputs X F R E) (S : StabInputs X F R) (hX : X1Link X)
    (hR : RedLink R) : PropCuspsFI X F R E :=
  propCuspsFI_of S E hX hR I.FD I.link I.fib I.mono I.premise_cusps I.cusps I.cusps61_22

/-- `Prop43Rest` from `FIInputs`. -/
theorem prop43Rest (I : FIInputs X F R E) (S : StabInputs X F R) (hX : X1Link X)
    (hR : RedLink R) : Prop43Rest X F R E :=
  prop43Rest_of S E hX hR I.FD I.link I.fib I.premise43 I.fi43 I.lift43

/-- `Prop37Rest` from its first part (kept: the characteristic-0 statement at `d = 9`) and
`FIInputs` (the second part). -/
theorem prop37Rest (I : FIInputs X F R E) (S : StabInputs X F R) (hX : X1Link X)
    (hR : RedLink R) (nonic : ∀ w : PointOfOrder 9 37, X.dia 4 (X.pt w) ≠ X.pt w) :
    Prop37Rest X F R E :=
  ⟨nonic, prop37Rest2_of S E hX hR I.FD I.link I.fib I.premise37 I.fi37 I.lift37⟩

end FIInputs

/-! ## Degenerate models

* `FormalImm := True`: the records (`FICusps`, `FI37`, `FI43`) hold trivially, and `LemFIb` becomes
  the statement that reduction modulo `2` is injective on the effective divisors of `X_H` over `ℚ`
  (`lemFIb_true_injective`), which is false for the intended curves (for `d ≥ gon_ℚ X_H` the set
  `X_H^{(d)}(ℚ)` is infinite and `X_H^{(d)}(𝔽₂)` is finite); `lemFIb_true_refuted` makes this
  precise: any two distinct effective divisors with the same reduction refute it. So the content
  is split between (E/O) `lem:fi` b) and (F) `FormalImm`, coupled through the abstract predicate.
* `FormalImm := False`: the records fail as soon as one sum of rational cusps of the right degree
  exists (`cuspRecord_false`).
* With every reduction on the `𝔽₂`-rational cusps (`Z ≡ 0`): `fi_exclusion` shows that the inputs
  exclude every witness at the primes of `cuspTable`, so they are not satisfiable by such a
  reduction if witnesses exist; A2's `red_rat_cusp_moves` excludes a reduction collapsing the
  rational cusps under `StabInputs`.
-/

section Degenerate

variable {X : X1Model} {F : F2Model}

theorem lemFIb_true_injective (FD : FIData X F) (fib : LemFIb FD)
    (htrue : ∀ p k (x : Multiset (FD.Pt p k)), FD.FormalImm p k x) {p k : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hpre : FD.Premise p k) :
    Function.Injective (fun D : Multiset (FD.Cl p k) => FD.redD D) := by
  intro D₁ D₂ h
  exact fib hp h5 hpre _ (htrue p k _) D₁ D₂ rfl h.symm

theorem lemFIb_true_refuted (FD : FIData X F)
    (htrue : ∀ p k (x : Multiset (FD.Pt p k)), FD.FormalImm p k x) {p k : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hpre : FD.Premise p k) (D₁ D₂ : Multiset (FD.Cl p k)) (hne : D₁ ≠ D₂)
    (hred : FD.redD D₁ = FD.redD D₂) : ¬ LemFIb FD :=
  fun fib => hne (lemFIb_true_injective FD fib htrue hp h5 hpre hred)

theorem cuspRecord_false (FD : FIData X F) (hfalse : ∀ p k (x : Multiset (FD.Pt p k)),
    ¬ FD.FormalImm p k x) {r : FIEntry} (hr : r ∈ cuspTable) (C' : Multiset (F.Pt r.p))
    (hC : ∀ c ∈ C', F.kind c = FKind.ratCusp) (hd : F.divDeg C' = r.deg) : ¬ FICusps FD :=
  fun rec => hfalse _ _ _ (rec r hr C' hC hd)

end Degenerate

end Paper57.Stage2.FI
