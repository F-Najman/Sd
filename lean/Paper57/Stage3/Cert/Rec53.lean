import Paper57.Stage3.Cert.Rel53
import Paper57.Stage2.Rel.Core

/-!
# Paper 57, Stage 3, track C: the record `Rec53` from an (M) identification and kernel certificates

Stage 2's `Paper57.Stage2.Rel.Rec53 RD orb` (fields `orb_rat`, `orb_deg`, `rank_orb`, `rank_ss`, all
(F), citing `degree21/verify53_q3.log` lines 2–3) is proved here (`rec53_of`) from

* the (M) identification `Ident53 RD orb cusp` below: a labelling `cusp : Fin 26 → F.Pt 53` of the
  `𝔽₂`-rational cusps (`cusp k = ⟨g⟩^k c₀`, `g = DiamondRoot` of `full53/units_data.m`), the two
  orbits of `⟨10⟩` as the even and the odd cusps, and the statement that the abstract rank condition
  `RD.RankCond 53 key53 21 1` at `x̄` holds when the explicit cotangent vectors at `x̄` (`R53.vec`)
  have only the expected relation (`R53.CotKer`);
* the kernel-checked linear algebra `R53.cotKer_orb`, `R53.cotKer_ss` (`Rel53.lean`), which replace
  the archive's profile computation.

So the (F) record is replaced by (M) + kernel. What the (M) fields say, in the notation of
`Rel53Basic.lean`: the matrix of the cotangent map of `f_{t,21}` at `x̄` (with the basis of the
cotangent space of `X₁(53)^{(21)}_{𝔽₂}` at `x̄` given by the jets of the local parameters `q` at the
cusps, transported by the diamond operators, and the basis of `B` at `SS₁₃`) has the columns `vec q`,
`q ∈ XSet c r`, and the tangent space of `L = R + π^*Y^{(1)}` at `x̄` is spanned by the fibre vector
`fib c 0` (resp. by `psi`, the direction of the fibre `SS₁₃` of `π`).
-/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Rel

/-- The rational cuspidal divisor `∑_k r_k c_k`. -/
def ratDiv {F : F2Model} (cusp : Fin 26 → F.Pt 53) (r : Fin 26 → ℕ) : Multiset (F.Pt 53) :=
  ∑ k, Multiset.replicate (r k) (cusp k)

/-- A multiplicity vector on the `26` cusps as a function on `ℕ` (zero from `26` on). -/
def ext26 (r : Fin 26 → ℕ) : ℕ → ℕ := fun k => if h : k < 26 then r ⟨k, h⟩ else 0

/-- The orbit `i` of `⟨10⟩` on the rational cusps: the `c_k` with `k ≡ i (mod 2)`. -/
def orbOf {F : F2Model} (cusp : Fin 26 → F.Pt 53) (i : Bool) : Multiset (F.Pt 53) :=
  (Finset.univ.filter fun k : Fin 26 => k.val % 2 = i.toNat).val.map cusp

/-- (M) **The identification at `53`** of the explicit data of `Data53.lean` with the objects of
`prop:53`, for the labelling `cusp` of the rational cusps. -/
structure Ident53 {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (RD : RelData Q F)
    (orb : Bool → Multiset (F.Pt 53)) (cusp : Fin 26 → F.Pt 53) : Prop where
  /-- (M) `c_k = ⟨g⟩^k c₀` is an `𝔽₂`-rational cusp of `X₁(53)_{𝔽₂}` -/
  rat : ∀ k, F.kind (cusp k) = FKind.ratCusp
  /-- (M) of degree `1` -/
  deg1 : ∀ k, F.deg (cusp k) = 1
  /-- (M) the `c_k` are distinct (`Δ(53)` acts simply transitively on the `26` rational cusps) -/
  inj : Function.Injective cusp
  /-- (M) and they are all the rational cusps -/
  surj : ∀ c : F.Pt 53, F.kind c = FKind.ratCusp → ∃ k, cusp k = c
  /-- (M) the two orbits of `⟨10⟩` are the even and the odd cusps (`⟨10⟩` generates `⟨g²⟩`;
  `export53.py` asserts `D² ∈ ⟨D^{log 10}⟩`) -/
  orb_eq : ∀ i, orb i = orbOf cusp i
  /-- (E/O)+(M) (the matrix form of the rank condition of `lem:relD`; logically equivalent to the record; Stage 3 review of track C) at `x̄ = orb i + R̄`, `R̄ = ∑ r_k c_k` of degree `8`: the matrix of the cotangent map of
  `f_{t,21}` (`t = (⟨10⟩ - 1)A₃`) at `x̄` has the columns `R53.vec q`, `q ∈ R53.XSet i r`, and the
  tangent space of `L = R + π^*Y^{(1)}` at `x̄` is spanned by `R53.fib i 0`; so if these are the
  only relations (`R53.CotKer`), the rank condition of `lem:relD` holds -/
  ident_orb : ∀ (i : Bool) (r : Fin 26 → ℕ), ∑ k, r k = 8 → R53.CotKer i.toNat (ext26 r) →
    RD.RankCond 53 key53 21 1 (orb i + ratDiv cusp r) (ratDiv cusp r)
  /-- (E/O)+(M) (as `ident_orb`) the same at `x̄ = s + R̄` for the supersingular closed point `s = SS₁₃` of degree `13`
  (`R53.ss53` the columns of `B = coeff(t z, 13)`, the tangent space of `L` spanned by `R53.psi`) -/
  ident_ss : ∀ s : F.Pt 53, F.kind s = FKind.supersingular → F.deg s = 13 →
    ∀ r : Fin 26 → ℕ, ∑ k, r k = 8 → R53.CotKer 2 (ext26 r) →
      RD.RankCond 53 key53 21 1 ({s} + ratDiv cusp r) (ratDiv cusp r)

section

variable {F : F2Model} {cusp : Fin 26 → F.Pt 53}

theorem sum_ext26 (r : Fin 26 → ℕ) : ∑ k ∈ Finset.range 26, ext26 r k = ∑ k, r k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ext26, k.isLt]

theorem count_ratDiv [DecidableEq (F.Pt 53)] (hinj : Function.Injective cusp) (r : Fin 26 → ℕ)
    (k : Fin 26) : (ratDiv cusp r).count (cusp k) = r k := by
  rw [ratDiv, Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Multiset.count_replicate, if_neg]
    intro h; exact hb (hinj h)
  · simp

theorem card_ratDiv (r : Fin 26 → ℕ) : Multiset.card (ratDiv cusp r) = ∑ k, r k := by
  simp [ratDiv, Multiset.card_sum]

theorem divDeg_of_deg1 (hdeg : ∀ k, F.deg (cusp k) = 1) (Z : Multiset (F.Pt 53))
    (hZ : ∀ c ∈ Z, ∃ k, cusp k = c) : F.divDeg Z = Multiset.card Z := by
  unfold F2Model.divDeg
  rw [Multiset.map_congr rfl (g := fun _ => 1)]
  · simp
  · intro c hc
    obtain ⟨k, rfl⟩ := hZ c hc
    exact hdeg k

/-- A rational cuspidal divisor is `ratDiv cusp r` for its multiplicity vector `r`. -/
theorem exists_ratDiv (hinj : Function.Injective cusp)
    (hsurj : ∀ c : F.Pt 53, F.kind c = FKind.ratCusp → ∃ k, cusp k = c)
    (Rb : Multiset (F.Pt 53)) (hRb : ∀ c ∈ Rb, F.kind c = FKind.ratCusp) :
    ∃ r : Fin 26 → ℕ, Rb = ratDiv cusp r := by
  classical
  refine ⟨fun k => Rb.count (cusp k), ?_⟩
  ext c
  by_cases hc : ∃ k, cusp k = c
  · obtain ⟨k, rfl⟩ := hc
    rw [count_ratDiv hinj]
  · have h1 : c ∉ Rb := fun h => hc (hsurj c (hRb c h))
    rw [Multiset.count_eq_zero_of_notMem h1]
    symm
    rw [Multiset.count_eq_zero]
    intro h
    simp only [ratDiv, Multiset.mem_sum, Finset.mem_univ, true_and] at h
    obtain ⟨k, hk⟩ := h
    exact hc ⟨k, (Multiset.eq_of_mem_replicate hk).symm⟩

end

/-- **`Rec53` from the (M) identification and the kernel certificates.** -/
theorem rec53_of {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} {RD : RelData Q F}
    {orb : Bool → Multiset (F.Pt 53)} {cusp : Fin 26 → F.Pt 53} (I : Ident53 RD orb cusp) :
    Rec53 RD orb := by
  classical
  have hcusp : ∀ i, ∀ c ∈ orb i, ∃ k, cusp k = c := by
    intro i c hc
    rw [I.orb_eq, orbOf, Multiset.mem_map] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact ⟨k, rfl⟩
  -- every rational cuspidal divisor of degree `8` is `ratDiv cusp r` with `∑ r = 8`
  have hR : ∀ Rb : Multiset (F.Pt 53), (∀ c ∈ Rb, F.kind c = FKind.ratCusp) → F.divDeg Rb = 8 →
      ∃ r : Fin 26 → ℕ, ∑ k, r k = 8 ∧ Rb = ratDiv cusp r := by
    intro Rb hRb hdeg
    obtain ⟨r, rfl⟩ := exists_ratDiv I.inj I.surj Rb hRb
    refine ⟨r, ?_, rfl⟩
    rw [divDeg_of_deg1 I.deg1 _ (fun c hc => I.surj c (hRb c hc)), card_ratDiv] at hdeg
    exact hdeg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c hc
    obtain ⟨k, rfl⟩ := hcusp i c hc
    exact I.rat k
  · intro i
    rw [divDeg_of_deg1 I.deg1 _ (hcusp i), I.orb_eq, orbOf, Multiset.card_map,
      Finset.card_val]
    cases i <;> decide
  · intro i Rb hRb hdeg
    obtain ⟨r, hr, rfl⟩ := hR Rb hRb hdeg
    refine I.ident_orb i r hr (R53.cotKer_orb ?_ _ (by rw [sum_ext26]; exact hr))
    cases i <;> decide
  · intro s hs hd Rb hRb hdeg
    obtain ⟨r, hr, rfl⟩ := hR Rb hRb hdeg
    exact I.ident_ss s hs hd r hr (R53.cotKer_ss _ (by rw [sum_ext26]; exact hr))

end Paper57.Stage3.Cert
