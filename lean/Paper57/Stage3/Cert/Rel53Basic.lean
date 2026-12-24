import Paper57.Stage3.Cert.GF2
import Paper57.Stage3.Cert.Data53

/-!
# Paper 57, Stage 3, track C: the rank conditions of `prop:53`, statement and reduction

Manuscript `Overleaf manuscript` d0a14d8, `sections/06_exceptions.tex`, proof of `prop:53`; archive
`degree21/verify53_q3.py` (`verify53_q3.log` lines 2–3). Data: `Data53.lean`.

**Positions.** A position `q = (k, j)` with `k < 26` is the jet of order `j` at the `𝔽₂`-rational
cusp `c_k = ⟨g⟩^k c₀` of `X₁(53)_{𝔽₂}`; `q = (26, j)`, `j < 13`, is the `j`-th coordinate of the
cotangent space of the supersingular closed point `SS₁₃` (in the basis of `B`). `vec q` is the
cotangent vector at `q` (a bitmask, `Data53.lean`), `v q = bv (vec q) : ℕ → ZMod 2`.

**Cases.** `c = 0, 1`: `x̄ = orb c + R̄`, where `orb c` is the orbit of `⟨10⟩` (equivalently of
`⟨g⟩²`) on the rational cusps formed by the `c_k` with `k ≡ c (mod 2)`; `c = 2`: `x̄ = SS₁₃ + R̄`.
In both, `R̄ = ∑ r_k c_k` is rational cuspidal of degree `8`, and the positions of `x̄` are `XSet c r`
(the multiplicity at `c_k` is `mult c r k = r k + [c < 2 ∧ k ≡ c]`).

**The rank condition** (`CotKer c r`): every relation `x` (finitely supported, coefficients in
`𝔽₂`) among the vectors at the positions of `x̄` is `0` or the base relation `base c`: the fibre
relation `fib c 0 = ∑_{k ≡ c} e_(k,0)` (the tangent vector of `π^*Y` along the orbit), resp. the
kernel vector `psi` of `B` at `SS₁₃`.

**Reduction** (proved here): for each profile `p = prof t` (`t < 79`), independence of the vectors on
`XSet c p \ Des c p` (`Des`: one designated position for each full block `(o, j)` of `XSet c p`,
i.e. a level `j` occupied at all `13` cusps of the orbit `o`, plus `(26, J0)` when `c = 2`) implies
`CotKer c r` for every `r ≤ p` of degree `8` (`cotKer_of_profile`, via the deletion lemma and the fibre
relations `fib o j`, which are checked in the kernel); every `r` of degree `8` is below some profile
(`cover`). The independence on `XSet c p \ Des c p` is `redList c p` (`mem_redList`) and is certified
in `Rel53Cert{0,1,2}.lean`.
-/

namespace Paper57.Stage3.Cert.R53

open Paper57.Stage3.Cert

/-- The cotangent vector (bitmask) at a position. -/
def vec (q : ℕ × ℕ) : ℕ := if q.1 = 26 then ss53.getD q.2 0 else (cols53.getD q.1 []).getD q.2 0

/-- The cotangent vector at a position, in `𝔽₂^(ℕ)`. -/
def v (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (vec q)

/-- The multiplicity of `x̄` at the cusp `c_k` (case `c`, rational cuspidal part `r`). -/
def mult (c : ℕ) (r : ℕ → ℕ) (k : ℕ) : ℕ := r k + if c < 2 ∧ k % 2 = c then 1 else 0

/-- The positions of `x̄` (case `c`, rational cuspidal part `r`). -/
def XSet (c : ℕ) (r : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {q | (c = 2 ∧ q.1 = 26 ∧ q.2 < 13) ∨ (q.1 < 26 ∧ q.2 < mult c r q.1)}

/-- The block `(o, j)` (level `j` at the `13` cusps `c_{o+2s}`) is full in `XSet c r`. -/
def fullB (c : ℕ) (r : ℕ → ℕ) (o j : ℕ) : Bool :=
  (List.range 13).all fun s => decide (j < mult c r (o + 2 * s))

/-- The designated positions: `(o, j)` for the full blocks (`o < 2`, `j < 9`), and `(26, J0)` when
`c = 2`. -/
def Des (c : ℕ) (r : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range 2 ×ˢ Finset.range 9).filter fun q => fullB c r q.1 q.2 = true) ∪
    (if c = 2 then {((26 : ℕ), J0)} else ∅)

/-- The positions of `XSet c r` that are not designated, as a list. -/
def redList (c : ℕ) (r : ℕ → ℕ) : List (ℕ × ℕ) :=
  (if c = 2 then ((List.range 13).filter fun j => j != J0).map fun j => ((26 : ℕ), j) else []) ++
    (List.range 26).flatMap fun k =>
      ((List.range (mult c r k)).filter fun j => !(decide (k < 2) && decide (j < 9) && fullB c r k j)).map
        fun j => (k, j)

/-- The `79` profiles: `3` everywhere; `8` at `k` and `2` elsewhere (`t = 1 + k`); `5` at `k`, `4` at
the other cusps `l ≡ h (mod 2)` and `1` elsewhere (`t = 27 + 2k + h`). -/
def prof (t : ℕ) : ℕ → ℕ := fun l =>
  if t = 0 then 3
  else if t ≤ 26 then (if l = t - 1 then 8 else 2)
  else if l = (t - 27) / 2 then 5 else if l % 2 = (t - 27) % 2 then 4 else 1

/-- All the certificates of one case. -/
def checkAll (c : ℕ) (certs : List (List (ℕ × ℕ))) : Bool :=
  (List.range 79).all fun t => checkIndep ((redList c (prof t)).map vec) (certs.getD t [])

theorem checkAll_spec (c : ℕ) (certs : List (List (ℕ × ℕ))) (h : checkAll c certs = true) :
    ∀ t < 79, checkIndep ((redList c (prof t)).map vec) (certs.getD t []) = true := by
  intro t ht
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  exact h t ht

/-! ### The relations -/

/-- The fibre relation of the block `(o, j)`: `∑_{s < 13} e_(o+2s, j)`. -/
noncomputable def fib (o j : ℕ) : ℕ × ℕ →₀ ZMod 2 :=
  ∑ s ∈ Finset.range 13, Finsupp.single (o + 2 * s, j) 1

/-- The kernel vector of `B`: `∑_{j ∈ ssKer53} e_(26, j)`. -/
noncomputable def psi : ℕ × ℕ →₀ ZMod 2 :=
  ∑ j ∈ Finset.range 13, if ssKer53.testBit j then Finsupp.single ((26 : ℕ), j) 1 else 0

/-- The base relation of case `c`. -/
noncomputable def base (c : ℕ) : ℕ × ℕ →₀ ZMod 2 := if c = 2 then psi else fib c 0

/-- **The rank condition** (explicit form): every relation among the cotangent vectors at the
positions of `x̄` is `0` or the base relation. -/
def CotKer (c : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ x : ℕ × ℕ →₀ ZMod 2, ↑x.support ⊆ XSet c r →
    Finsupp.linearCombination (ZMod 2) v x = 0 → x = 0 ∨ x = base c

theorem fib_apply {o : ℕ} (ho : o < 2) (j : ℕ) (q : ℕ × ℕ) :
    fib o j q = if q.2 = j ∧ q.1 % 2 = o ∧ q.1 < 26 then 1 else 0 := by
  classical
  unfold fib
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  obtain ⟨k, j'⟩ := q
  split_ifs with h
  · obtain ⟨rfl, hk2, hk26⟩ := h
    rw [Finset.sum_eq_single (k / 2)]
    · rw [if_pos]; ext <;> simp <;> omega
    · intro s _ hs
      rw [if_neg]; intro he; simp only [Prod.mk.injEq] at he; omega
    · intro hs; simp at hs; omega
  · refine Finset.sum_eq_zero fun s hs => ?_
    rw [if_neg]
    intro he
    simp only [Prod.mk.injEq] at he
    simp only [Finset.mem_range] at hs
    exact h ⟨he.2.symm, by omega, by omega⟩

theorem psi_apply (q : ℕ × ℕ) :
    psi q = if q.1 = 26 ∧ q.2 < 13 ∧ ssKer53.testBit q.2 = true then 1 else 0 := by
  classical
  unfold psi
  rw [Finset.sum_apply']
  obtain ⟨k, j'⟩ := q
  split_ifs with h
  · obtain ⟨rfl, hj, hb⟩ := h
    rw [Finset.sum_eq_single j']
    · simp [hb]
    · intro s _ hs
      split_ifs <;> simp [Finsupp.single_apply, hs]
    · intro hs; simp at hs; omega
  · refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_range] at hs
    split_ifs with hb
    · rw [Finsupp.single_apply, if_neg]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1.symm, by omega, by rw [← he.2]; exact hb⟩
    · rfl

/-- The fibre relations and `psi` are relations (kernel check of `xor`s). -/
def relCheck : Bool :=
  ((List.range 2).all fun o => (List.range 9).all fun j =>
      xorRange (fun s => vec (o + 2 * s, j)) 13 == 0) &&
    xorRange (fun j => if ssKer53.testBit j then vec (26, j) else 0) 13 == 0 &&
    ssKer53.testBit J0 && decide (J0 < 13)

theorem relCheck_true : relCheck = true := by decide +kernel

theorem lc_single_sum {ι : Type*} (f : ι → ℕ × ℕ) (s : Finset ι) :
    Finsupp.linearCombination (ZMod 2) v (∑ i ∈ s, Finsupp.single (f i) 1) = ∑ i ∈ s, v (f i) := by
  rw [map_sum]; simp [Finsupp.linearCombination_single]

theorem fib_rel {o j : ℕ} (ho : o < 2) (hj : j < 9) :
    Finsupp.linearCombination (ZMod 2) v (fib o j) = 0 := by
  have h := relCheck_true
  simp only [relCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h0 := h.1.1.1 o ho j hj
  rw [fib, lc_single_sum]
  have := bv_xorRange (fun s => vec (o + 2 * s, j)) 13
  rw [h0, bv_zero] at this
  exact this.symm

theorem psi_rel : Finsupp.linearCombination (ZMod 2) v psi = 0 := by
  have h := relCheck_true
  simp only [relCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h0 := h.1.1.2
  have := bv_xorRange (fun j => if ssKer53.testBit j then vec (26, j) else 0) 13
  rw [h0, bv_zero] at this
  rw [psi, map_sum, this]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Finsupp.linearCombination_single, v, bv_zero]

theorem J0_bit : ssKer53.testBit J0 = true ∧ J0 < 13 := by
  have h := relCheck_true
  simp only [relCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

/-! ### Membership in `redList` -/

theorem fullB_iff (c : ℕ) (r : ℕ → ℕ) (o j : ℕ) :
    fullB c r o j = true ↔ ∀ s < 13, j < mult c r (o + 2 * s) := by
  simp [fullB, List.all_eq_true, List.mem_range]

theorem mem_Des (c : ℕ) (r : ℕ → ℕ) (q : ℕ × ℕ) :
    q ∈ Des c r ↔ (q.1 < 2 ∧ q.2 < 9 ∧ fullB c r q.1 q.2 = true) ∨ (c = 2 ∧ q = (26, J0)) := by
  unfold Des
  split_ifs with hc <;> simp [hc, Finset.mem_product, and_assoc] <;> tauto

theorem mem_redList (c : ℕ) (r : ℕ → ℕ) (q : ℕ × ℕ) :
    q ∈ redList c r ↔ q ∈ XSet c r ∧ q ∉ Des c r := by
  obtain ⟨k, j⟩ := q
  have hJ := J0_bit.2
  simp only [redList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, XSet, Set.mem_ofPred_eq, mem_Des, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨k', hk', j', ⟨hj', hf⟩, rfl, rfl⟩)
    · split_ifs at h with hc
      · simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq,
          Prod.mk.injEq] at h
        obtain ⟨j', ⟨hj', hne⟩, rfl, rfl⟩ := h
        refine ⟨Or.inl ⟨hc, rfl, hj'⟩, ?_⟩
        rintro (⟨h1, -⟩ | ⟨-, -, h2⟩)
        · omega
        · exact hne h2
      · simp at h
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      refine ⟨Or.inr ⟨hk', hj'⟩, ?_⟩
      rintro (⟨h1, h2, h3⟩ | ⟨-, h4, -⟩)
      · rcases hf with (h | h) | h
        · exact h h1
        · exact h h2
        · rw [h3] at h; exact absurd h (by decide)
      · omega
  · rintro ⟨hX, hD⟩
    rcases hX with ⟨hc, rfl, hj⟩ | ⟨hk, hj⟩
    · left
      rw [if_pos hc]
      simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq,
        Prod.mk.injEq]
      refine ⟨j, ⟨hj, fun h => hD (Or.inr ⟨hc, ?_⟩)⟩, ?_⟩ <;> simp_all
    · right
      refine ⟨k, hk, j, ⟨hj, ?_⟩, rfl, rfl⟩
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : k < 2
      · by_cases h2 : j < 9
        · right
          cases hf : fullB c r k j
          · rfl
          · exact absurd (Or.inl ⟨h1, h2, hf⟩) hD
        · left; right; exact h2
      · left; left; exact h1

theorem indep_of_check (c : ℕ) (p : ℕ → ℕ) (cert : List (ℕ × ℕ))
    (h : checkIndep ((redList c p).map vec) cert = true) :
    LinearIndepOn (ZMod 2) v (XSet c p \ ↑(Des c p)) := by
  have := linearIndepOn_of_check vec (redList c p) cert h
  have e : {q | q ∈ redList c p} = XSet c p \ ↑(Des c p) := by
    ext q; simp [mem_redList]
  rw [e] at this
  exact this

/-! ### From a profile to all `r` below it -/

theorem XSet_mono {c : ℕ} {r p : ℕ → ℕ} (h : ∀ k < 26, r k ≤ p k) : XSet c r ⊆ XSet c p := by
  intro q hq
  rcases hq with h1 | ⟨hk, hj⟩
  · exact Or.inl h1
  · right; refine ⟨hk, lt_of_lt_of_le hj ?_⟩
    unfold mult; have := h q.1 hk; omega

/-- The relation attached to a designated position. -/
noncomputable def rho (q : ℕ × ℕ) : ℕ × ℕ →₀ ZMod 2 := if q.1 = 26 then psi else fib q.1 q.2

/-- Thirteen cusps of an orbit carry at most the whole degree. -/
theorem orbit_sum_le (r : ℕ → ℕ) {o : ℕ} (ho : o < 2) :
    ∑ s ∈ Finset.range 13, r (o + 2 * s) ≤ ∑ k ∈ Finset.range 26, r k := by
  have hinj : Set.InjOn (fun s => o + 2 * s) ↑(Finset.range 13) := by
    intro a _ b _ h; simp only at h; omega
  rw [← Finset.sum_image (f := r) hinj]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
  omega

theorem cotKer_of_profile {c : ℕ} (hc : c < 3) {p : ℕ → ℕ}
    (hind : LinearIndepOn (ZMod 2) v (XSet c p \ ↑(Des c p))) {r : ℕ → ℕ}
    (hrp : ∀ k < 26, r k ≤ p k) (hdeg : ∑ k ∈ Finset.range 26, r k = 8) : CotKer c r := by
  classical
  intro x hx hrel
  have hJ := J0_bit
  have hxp : ↑x.support ⊆ XSet c p := hx.trans (XSet_mono hrp)
  -- facts on the designated positions
  have hDes : ∀ d ∈ Des c p, (d.1 < 2 ∧ d.2 < 9 ∧ fullB c p d.1 d.2 = true) ∨
      (c = 2 ∧ d = (26, J0)) := fun d hd => (mem_Des c p d).mp hd
  have hρrel : ∀ d ∈ Des c p, Finsupp.linearCombination (ZMod 2) v (rho d) = 0 := by
    intro d hd
    rcases hDes d hd with ⟨h1, h2, -⟩ | ⟨-, rfl⟩
    · rw [rho, if_neg (by omega)]; exact fib_rel h1 h2
    · rw [rho, if_pos rfl]; exact psi_rel
  have hρsupp : ∀ d ∈ Des c p, ↑(rho d).support ⊆ XSet c p := by
    intro d hd q hq
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hq
    rcases hDes d hd with ⟨h1, h2, h3⟩ | ⟨hc2, rfl⟩
    · rw [rho, if_neg (by omega), fib_apply h1] at hq
      split_ifs at hq with hq'
      · obtain ⟨hq2, hq1, hq26⟩ := hq'
        right
        refine ⟨hq26, ?_⟩
        have := (fullB_iff c p d.1 d.2).mp h3 (q.1 / 2) (by omega)
        rw [hq2]
        have e : d.1 + 2 * (q.1 / 2) = q.1 := by omega
        rwa [e] at this
      · exact absurd rfl hq
    · rw [rho, if_pos rfl, psi_apply] at hq
      split_ifs at hq with hq'
      · exact Or.inl ⟨hc2, hq'.1, hq'.2.1⟩
      · exact absurd rfl hq
  have hρD : ∀ d ∈ Des c p, ∀ d' ∈ Des c p, rho d d' = if d = d' then 1 else 0 := by
    intro d hd d' hd'
    rcases hDes d hd with ⟨h1, h2, -⟩ | ⟨hc2, rfl⟩ <;>
      rcases hDes d' hd' with ⟨h1', h2', -⟩ | ⟨-, rfl⟩
    · rw [rho, if_neg (by omega), fib_apply h1]
      obtain ⟨a, b⟩ := d; obtain ⟨a', b'⟩ := d'
      simp only at h1 h1' ⊢
      by_cases he : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := he; simp; omega
      · rw [if_neg, if_neg]
        · intro h; simp only [Prod.mk.injEq] at h; exact he h
        · intro h; apply he; constructor <;> omega
    · rw [rho, if_neg (by omega), fib_apply h1, if_neg (by simp), if_neg]
      intro h; subst h; simp at h1
    · rw [rho, if_pos rfl, psi_apply, if_neg (fun h => absurd h.1 (by omega)), if_neg]
      intro h; subst h; simp at h1'
    · rw [rho, if_pos rfl, psi_apply, if_pos ⟨rfl, hJ.2, hJ.1⟩, if_pos rfl]
  have hsum := eq_sum_of_linearIndepOn_diff (Des c p) rho hind hρrel hρsupp hρD x hxp hrel
  -- the base position
  set b : ℕ × ℕ := if c = 2 then (26, J0) else (c, 0) with hb
  have hbD : b ∈ Des c p := by
    rw [mem_Des]
    by_cases hc2 : c = 2
    · right; exact ⟨hc2, by rw [hb, if_pos hc2]⟩
    · left
      rw [hb, if_neg hc2]
      refine ⟨by omega, by norm_num, ?_⟩
      rw [fullB_iff]
      intro s _
      simp only [mult]
      rw [if_pos ⟨by omega, by omega⟩]
      omega
  -- every other designated coefficient vanishes (degree `8 < 13`)
  have hzero : ∀ d ∈ Des c p, d ≠ b → x d = 0 := by
    intro d hd hdb
    rcases hDes d hd with ⟨h1, h2, h3⟩ | ⟨hc2, rfl⟩
    · by_contra hxd
      have hval : ∀ s < 13, x (d.1 + 2 * s, d.2) = x d := by
        intro s hs
        conv_lhs => rw [hsum]
        rw [Finset.sum_apply', Finset.sum_eq_single d]
        · rw [Finsupp.smul_apply, rho, if_neg (by omega), fib_apply h1,
            if_pos ⟨rfl, by omega, by omega⟩, smul_eq_mul, mul_one]
        · intro d' hd' hne
          rw [Finsupp.smul_apply]
          rcases hDes d' hd' with ⟨h1', -, -⟩ | ⟨-, rfl⟩
          · rw [rho, if_neg (by omega), fib_apply h1', if_neg, smul_zero]
            rintro ⟨e1, e2, -⟩
            apply hne
            obtain ⟨a, b'⟩ := d'; obtain ⟨a0, b0⟩ := d
            simp only at e1 e2 h1 h1' ⊢
            rw [Prod.mk.injEq]; constructor <;> omega
          · rw [rho, if_pos rfl, psi_apply, if_neg (fun h => absurd h.1 (by omega)), smul_zero]
        · intro h; exact absurd hd h
      have hin : ∀ s < 13, d.2 < mult c r (d.1 + 2 * s) := by
        intro s hs
        have hmem : (d.1 + 2 * s, d.2) ∈ (↑x.support : Set (ℕ × ℕ)) := by
          rw [Finset.mem_coe, Finsupp.mem_support_iff, hval s hs]; exact hxd
        rcases hx hmem with ⟨-, h26, -⟩ | ⟨-, hj⟩
        · simp only at h26; omega
        · exact hj
      have hge : ∀ s < 13, 1 ≤ r (d.1 + 2 * s) := by
        intro s hs
        have := hin s hs
        unfold mult at this
        split_ifs at this with hco
        · -- `d.1 = c`: then `d.2 ≠ 0`, as `d ≠ b`
          have hd2 : d.2 ≠ 0 := by
            intro h0; apply hdb
            rw [hb, if_neg (by omega)]
            obtain ⟨a, b'⟩ := d
            simp only at h0 hco ⊢
            rw [Prod.mk.injEq]; constructor <;> omega
          omega
        · omega
      have h13 : 13 ≤ ∑ s ∈ Finset.range 13, r (d.1 + 2 * s) := by
        calc 13 = ∑ s ∈ Finset.range 13, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun s hs => hge s (Finset.mem_range.mp hs)
      have := orbit_sum_le r h1
      omega
    · exact absurd (by rw [hb, if_pos hc2]) hdb
  have hx' : x = x b • rho b := by
    conv_lhs => rw [hsum]
    rw [Finset.sum_eq_single b]
    · intro d hd hdb; rw [hzero d hd hdb, zero_smul]
    · intro h; exact absurd hbD h
  have hρb : rho b = base c := by
    by_cases hc2 : c = 2
    · rw [hb, if_pos hc2, rho, if_pos rfl, base, if_pos hc2]
    · rw [hb, if_neg hc2, rho, if_neg (show ¬ c = 26 by omega), base, if_neg hc2]
  rw [hρb] at hx'
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases this (x b) with h0 | h1
  · left; rw [hx', h0, zero_smul]
  · right; rw [hx', h1, one_smul]

/-! ### The cover -/

theorem sum3_le (r : ℕ → ℕ) {a b e : ℕ} (ha : a < 26) (hb : b < 26) (he : e < 26) (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) : r a + r b + r e ≤ ∑ k ∈ Finset.range 26, r k := by
  have hs : ({a, b, e} : Finset ℕ) ⊆ Finset.range 26 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]; omega
  have := Finset.sum_le_sum_of_subset (f := r) hs
  rw [Finset.sum_insert (by simp [hab, hae]), Finset.sum_insert (by simp [hbe]),
    Finset.sum_singleton] at this
  omega

theorem sum2_le (r : ℕ → ℕ) {a b : ℕ} (ha : a < 26) (hb : b < 26) (hab : a ≠ b) :
    r a + r b ≤ ∑ k ∈ Finset.range 26, r k := by
  have hs : ({a, b} : Finset ℕ) ⊆ Finset.range 26 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]; omega
  have := Finset.sum_le_sum_of_subset (f := r) hs
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at this
  omega

theorem sum1_le (r : ℕ → ℕ) {a : ℕ} (ha : a < 26) : r a ≤ ∑ k ∈ Finset.range 26, r k :=
  Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)

/-- **Cover**: every `r` of degree `8` on the `26` cusps is below one of the `79` profiles. -/
theorem cover (r : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 26, r k = 8) :
    ∃ t < 79, ∀ k < 26, r k ≤ prof t k := by
  by_cases h3 : ∀ k < 26, r k ≤ 3
  · exact ⟨0, by norm_num, fun k hk => by simp [prof]; exact h3 k hk⟩
  push_neg at h3
  obtain ⟨k, hk, hk4⟩ := h3
  by_cases h2 : ∀ l < 26, l ≠ k → r l ≤ 2
  · refine ⟨1 + k, by omega, fun l hl => ?_⟩
    simp only [prof, if_neg (show 1 + k ≠ 0 by omega), if_pos (show 1 + k ≤ 26 by omega)]
    split_ifs with hlk
    · have := sum1_le r hl; omega
    · exact h2 l hl (by omega)
  push_neg at h2
  obtain ⟨l, hl, hlk, hl3⟩ := h2
  have hkl := sum2_le r hk hl (Ne.symm hlk)
  refine ⟨27 + 2 * k + l % 2, by omega, fun l' hl' => ?_⟩
  simp only [prof, if_neg (show 27 + 2 * k + l % 2 ≠ 0 by omega),
    if_neg (show ¬ 27 + 2 * k + l % 2 ≤ 26 by omega),
    show (27 + 2 * k + l % 2 - 27) / 2 = k by omega,
    show (27 + 2 * k + l % 2 - 27) % 2 = l % 2 by omega]
  split_ifs with h1 h2
  · subst h1; omega
  · by_cases hll : l' = l
    · subst hll; omega
    · have := sum3_le r hk hl hl' (Ne.symm hlk) (Ne.symm h1) (Ne.symm hll); omega
  · have hll : l' ≠ l := by intro h; subst h; exact h2 rfl
    have := sum3_le r hk hl hl' (Ne.symm hlk) (Ne.symm h1) (Ne.symm hll); omega

/-- **Assembly**: from the certificates of one case, `CotKer c r` for every `r` of degree `8`. -/
theorem cotKer_all {c : ℕ} (hc : c < 3) (certs : List (List (ℕ × ℕ)))
    (hcheck : ∀ t < 79, checkIndep ((redList c (prof t)).map vec) (certs.getD t []) = true)
    (r : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 26, r k = 8) : CotKer c r := by
  obtain ⟨t, ht, hle⟩ := cover r hdeg
  exact cotKer_of_profile hc (indep_of_check c (prof t) _ (hcheck t ht)) hle hdeg

end Paper57.Stage3.Cert.R53
