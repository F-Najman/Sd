import Paper57.Stage3.Cert.GF2
import Paper57.Stage3.Cert.Rel53Basic
import Paper57.Stage3.Cert2.Data53G

/-!
# Paper 57, Stage 3, track G: the formal immersion at `53` without a full orbit, statement and reduction

Manuscript `Overleaf manuscript` d0a14d8, proof of `prop:53` (case `Z = 0`, no full orbit of `⟨10⟩`); archive
`degree21/verify53_q3.py`, case `C_21` (`verify53_q3.log` line 3). Data: `Data53G.lean`.

**Positions.** `(k, j)`, `k < 26`, `j < 21`: the jet of order `j` at the rational cusp `c_k = ⟨g⟩^k c₀` of
`X₁(53)_{𝔽₂}`; `vec (k, j) = col(k, j) = t D^k q_(j+1)` (`t = (⟨10⟩ - 1)A₃`), `v = bv ∘ vec`.
`Indep m`: the jets at the positions of `∑ m_k c_k` (`j < m_k`) are independent (the criterion of `lem:fi`).

**Reduction** (proved here, `indep_of_jobOK`). Let `∑_{k<26} m_k = 21` with a zero of `m` in each parity
class (no full orbit). The low jets (`j < 3`) at the `26` cusps have exactly the `6` fibre relations
`fib o j` (`o < 2`, `j < 3`; kernel: the relations, and the independence of the `72` low jets at the cusps
`2, …, 25`, `lowIndep`). `P` (`pcol53`) is a linear map `𝔽₂^92 → 𝔽₂^12` killing the low jets (kernel,
`tabCheck`). A *configuration* `q` (a list of `26` values, `0` or `≥ 4`) covers `m` if `q_k ≠ 0 ⇔ m_k ≥ 4` and
`m_k ≤ q_k` there. Its certificate (`jobOK`) consists of
* entries `(d, H, L)`: a designated high position `d` and a relation `R_d = κ_d + lowF L` among the jets
  (`κ_d` the high positions of `q` selected by the bitmask `H`, `L` a low bitmask), with `κ_d(d') = δ` on the
  designated positions;
* an independence certificate of the `P`-images of the other high positions of `q`;
* the count check `countAll`: for every non-empty set of entries, with `H`, `L` the `xor` of their masks,
  `21 < ∑_{q_k ≠ 0} max(4, hdeg_k) + min_{s₀} z₀(s₀) + min_{s₁} z₁(s₁)`, where `hdeg_k` is one more than the
  largest high order used at `c_k` and `z_o(s)` counts the cusps `k ≡ o` with `q_k = 0` whose low pattern
  differs from `s`.
Then every relation `x` among the jets of `m` is `∑_d x_d R_d + ∑ y_{o,j} fib o j` (deletion lemmas, first
for the `P`-images of the high part, then for the low jets); if some `x_d ≠ 0`, the support of `x` would need
degree `> 21` (the count check), and if all `x_d = 0`, `x` is a fibre combination vanishing at a zero of each
parity class, so `x = 0`.
-/

namespace Paper57.Stage3.Cert2.G53

open Paper57.Stage3.Cert

/-- The jet (bitmask) at a position. -/
def vec (q : ℕ × ℕ) : ℕ := (cols53G.getD q.1 []).getD q.2 0

/-- The jet at a position, in `𝔽₂^(ℕ)`. -/
def v (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (vec q)

/-- The positions of `∑_{k<26} m_k c_k`. -/
def XSet (m : ℕ → ℕ) : Set (ℕ × ℕ) := {q | q.1 < 26 ∧ q.2 < m q.1}

/-- **The criterion of `lem:fi`** at `∑ m_k c_k`: the jets at its positions are independent. -/
def Indep (m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) v (XSet m)

/-! ### The projection `P` -/

/-- Column `l` of `P`. -/
def pimg (l : ℕ) : ℕ := pcol53.getD l 0

/-- `P x` for a bitmask `x` (bits `< 92`). -/
def pnat (x : ℕ) : ℕ := xorRange (fun l => if x.testBit l then pimg l else 0) 92

/-- `P` as a linear map on `𝔽₂^(ℕ)`. -/
noncomputable def PLin : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun f := ∑ l ∈ Finset.range 92, f l • bv (pimg l)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem PLin_bv (x : ℕ) : PLin (bv x) = bv (pnat x) := by
  show ∑ l ∈ Finset.range 92, bv x l • bv (pimg l) = _
  rw [pnat, bv_xorRange]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [bv]
  split_ifs <;> simp [bv_zero, bv]

theorem xorRange_zero (n : ℕ) : xorRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorRange, ih]; rfl

theorem pnat_zero : pnat 0 = 0 := by
  unfold pnat
  have hf : (fun l => if (0 : ℕ).testBit l then pimg l else 0) = fun _ => 0 := by
    funext l; simp
  rw [hf, xorRange_zero]

/-- `P col(k, j)` (table). -/
def wP (q : ℕ × ℕ) : ℕ := (wtab53.getD q.1 []).getD q.2 0

/-- Kernel check of the tables: lengths, `wP = P ∘ vec`, and `P` kills the low jets. -/
def tabCheck : Bool :=
  cols53G.length == 26 && wtab53.length == 26 &&
    (List.range 26).all fun k => (cols53G.getD k []).length == 21 && (wtab53.getD k []).length == 21 &&
      (List.range 21).all fun j => wP (k, j) == pnat (vec (k, j)) && (decide (3 ≤ j) || wP (k, j) == 0)

theorem tabCheck_true : tabCheck = true := by decide +kernel

theorem tab_facts : cols53G.length = 26 ∧ wtab53.length = 26 ∧ ∀ k < 26,
    (cols53G.getD k []).length = 21 ∧ (wtab53.getD k []).length = 21 ∧
      ∀ j < 21, wP (k, j) = pnat (vec (k, j)) ∧ (3 ≤ j ∨ wP (k, j) = 0) := by
  have h := tabCheck_true
  simp only [tabCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 k hk
  exact ⟨h4, h5, fun j hj => h6 j hj⟩

theorem vec_out (k j : ℕ) (h : ¬ (k < 26 ∧ j < 21)) : vec (k, j) = 0 ∧ wP (k, j) = 0 := by
  obtain ⟨h1, h2, h3⟩ := tab_facts
  by_cases hk : k < 26
  · have hj : 21 ≤ j := by omega
    obtain ⟨h4, h5, -⟩ := h3 k hk
    simp only [vec, wP]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [vec, wP]
    rw [List.getD_eq_default cols53G _ (by omega), List.getD_eq_default wtab53 _ (by omega)]
    simp

theorem wP_eq (q : ℕ × ℕ) : wP q = pnat (vec q) := by
  obtain ⟨k, j⟩ := q
  by_cases h : k < 26 ∧ j < 21
  · exact ((tab_facts.2.2 k h.1).2.2 j h.2).1
  · obtain ⟨h1, h2⟩ := vec_out k j h
    rw [h1, h2, pnat_zero]

theorem wP_low (k j : ℕ) (hj : j < 3) : wP (k, j) = 0 := by
  by_cases h : k < 26 ∧ j < 21
  · rcases ((tab_facts.2.2 k h.1).2.2 j h.2).2 with h' | h'
    · omega
    · exact h'
  · exact (vec_out k j h).2

theorem PLin_v (q : ℕ × ℕ) : PLin (v q) = bv (wP q) := by
  rw [v, PLin_bv, wP_eq]

/-- The `P`-image of the jet at a position. -/
def w (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (wP q)

/-! ### Positions -/

/-- The value of a configuration at the cusp `k`. -/
def qv (q : List ℕ) (k : ℕ) : ℕ := q.getD k 0

/-- The high positions of a configuration. -/
def HighSet (q : List ℕ) : Set (ℕ × ℕ) := {p | p.1 < 26 ∧ 3 ≤ p.2 ∧ p.2 < qv q p.1}

/-- The high positions of a configuration, as a list. -/
def highList (q : List ℕ) : List (ℕ × ℕ) :=
  (List.range 26).flatMap fun k => ((List.range (qv q k)).filter fun j => decide (3 ≤ j)).map fun j => (k, j)

theorem mem_highList (q : List ℕ) (p : ℕ × ℕ) : p ∈ highList q ↔ p ∈ HighSet q := by
  obtain ⟨k, j⟩ := p
  simp only [highList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq, HighSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k', hk', j', ⟨hj', h3⟩, rfl, rfl⟩; exact ⟨hk', h3, hj'⟩
  · rintro ⟨hk, h3, hj⟩; exact ⟨k, hk, j, ⟨hj, h3⟩, rfl, rfl⟩

theorem highList_nodup (q : List ℕ) : (highList q).Nodup := by
  unfold highList
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => by simpa using h) ?_
    exact (List.nodup_range).filter _
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    rw [Function.onFun, List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨j, -, rfl⟩ := hp1
    obtain ⟨j', -, h⟩ := hp2
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

/-- The low positions. -/
def LowSet : Set (ℕ × ℕ) := {p | p.1 < 26 ∧ p.2 < 3}

/-- The encoding of a position in the high bitmasks. -/
def enc (p : ℕ × ℕ) : ℕ := 21 * p.1 + p.2

/-! ### Finitely supported vectors from lists and masks -/

/-- The sum of the basis vectors at the entries of a list. -/
noncomputable def lsF (l : List (ℕ × ℕ)) : ℕ × ℕ →₀ ZMod 2 :=
  (l.map fun p => Finsupp.single p (1 : ZMod 2)).sum

theorem lc_lsF {u : ℕ × ℕ → ℕ → ZMod 2} (U : ℕ × ℕ → ℕ) (hu : ∀ p, u p = bv (U p))
    (l : List (ℕ × ℕ)) : Finsupp.linearCombination (ZMod 2) u (lsF l) = bv (xorList (l.map U)) := by
  induction l with
  | nil => simp [lsF, xorList, bv_zero]
  | cons a l ih =>
    simp only [lsF, List.map_cons, List.sum_cons, map_add, Finsupp.linearCombination_single,
      one_smul] at ih ⊢
    rw [ih, xorList, bv_xor, hu]

theorem lsF_apply (l : List (ℕ × ℕ)) (hl : l.Nodup) (p : ℕ × ℕ) :
    lsF l p = if p ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [lsF]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    simp only [lsF, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih hl'.2, Finsupp.single_apply]
    by_cases h : a = p
    · subst h; simp [hl'.1]
    · simp only [h, if_false, List.mem_cons, zero_add]
      by_cases h' : p ∈ l
      · simp [h']
      · simp [h', Ne.symm h]

theorem support_lsF (l : List (ℕ × ℕ)) : ↑(lsF l).support ⊆ {p | p ∈ l} := by
  intro p hp
  by_contra hn
  have : lsF l p = 0 := by
    clear hp
    induction l with
    | nil => simp [lsF]
    | cons a l ih =>
      simp only [Set.mem_setOf_eq, List.mem_cons, not_or] at hn
      simp only [lsF, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
      rw [ih hn.2, Finsupp.single_apply, if_neg (Ne.symm hn.1)]; simp
  exact (Finsupp.mem_support_iff.mp hp) this

/-- The low vector of a low bitmask (bit `3k + j` ↦ position `(k, j)`). -/
noncomputable def lowF (L : ℕ) : ℕ × ℕ →₀ ZMod 2 :=
  ∑ l ∈ Finset.range 78, if L.testBit l then Finsupp.single (l / 3, l % 3) 1 else 0

theorem lowF_apply (L k j : ℕ) :
    lowF L (k, j) = if k < 26 ∧ j < 3 then b2z (L.testBit (3 * k + j)) else 0 := by
  unfold lowF
  rw [Finset.sum_apply']
  split_ifs with h
  · rw [Finset.sum_eq_single (3 * k + j)]
    · have e1 : (3 * k + j) / 3 = k := by omega
      have e2 : (3 * k + j) % 3 = j := by omega
      split_ifs with hb <;> simp [e1, e2, hb, b2z]
    · intro l _ hl
      split_ifs
      · rw [Finsupp.single_apply, if_neg]
        intro he; simp only [Prod.mk.injEq] at he; omega
      · rfl
    · intro hl; simp at hl; omega
  · refine Finset.sum_eq_zero fun l hl => ?_
    simp only [Finset.mem_range] at hl
    split_ifs
    · rw [Finsupp.single_apply, if_neg]
      intro he; simp only [Prod.mk.injEq] at he; omega
    · rfl

theorem lc_lowF (L : ℕ) : Finsupp.linearCombination (ZMod 2) v (lowF L) =
    bv (xorRange (fun l => if L.testBit l then vec (l / 3, l % 3) else 0) 78) := by
  rw [lowF, map_sum, bv_xorRange]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Finsupp.linearCombination_single, v, bv_zero]

theorem lowF_low (L : ℕ) (p : ℕ × ℕ) (hp : p ∉ LowSet) : lowF L p = 0 := by
  obtain ⟨k, j⟩ := p
  rw [lowF_apply, if_neg]
  exact hp

/-! ### Low jets: the fibre relations are the only relations -/

/-- The designated low positions: the cusps `0`, `1` at the orders `0, 1, 2`. -/
def D0 : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 3

/-- The other low positions, as a list. -/
def lowList : List (ℕ × ℕ) := (List.range' 2 24).flatMap fun k => (List.range 3).map fun j => (k, j)

/-- Kernel check: the low certificate and the fibre relations at the orders `0, 1, 2`. -/
def lowCheck : Bool :=
  checkIndep (lowList.map vec) lowcert53 &&
    (List.range 2).all fun o => (List.range 3).all fun j => xorRange (fun s => vec (o + 2 * s, j)) 13 == 0

theorem lowCheck_true : lowCheck = true := by decide +kernel

theorem lowIndep : LinearIndepOn (ZMod 2) v (LowSet \ ↑D0) := by
  have h := lowCheck_true
  simp only [lowCheck, Bool.and_eq_true] at h
  have := linearIndepOn_of_check vec lowList lowcert53 h.1
  have e : {q | q ∈ lowList} = LowSet \ ↑D0 := by
    ext ⟨k, j⟩
    simp only [lowList, List.mem_flatMap, List.mem_range', List.mem_map, List.mem_range,
      Prod.mk.injEq, Set.mem_setOf_eq, LowSet, D0, Set.mem_diff, Finset.coe_product,
      Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨k', ⟨i, hi, rfl⟩, j', hj', rfl, rfl⟩; omega
    · rintro ⟨⟨hk, hj⟩, hn⟩; exact ⟨k, ⟨k - 2, by omega, by omega⟩, j, hj, rfl, rfl⟩
  rw [e] at this
  exact this

theorem fib_rel {o j : ℕ} (ho : o < 2) (hj : j < 3) :
    Finsupp.linearCombination (ZMod 2) v (R53.fib o j) = 0 := by
  have h := lowCheck_true
  simp only [lowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h0 := h.2 o ho j hj
  rw [R53.fib, map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  have := bv_xorRange (fun s => vec (o + 2 * s, j)) 13
  rw [h0, bv_zero] at this
  exact this.symm

/-- Every relation among the low jets is a combination of the fibre relations. -/
theorem low_eq (y : ℕ × ℕ →₀ ZMod 2) (hy : ↑y.support ⊆ LowSet)
    (hrel : Finsupp.linearCombination (ZMod 2) v y = 0) :
    y = ∑ d ∈ D0, y d • R53.fib d.1 d.2 := by
  classical
  refine eq_sum_of_linearIndepOn_diff D0 (fun d => R53.fib d.1 d.2) lowIndep ?_ ?_ ?_ y hy hrel
  · intro d hd
    simp only [D0, Finset.mem_product, Finset.mem_range] at hd
    exact fib_rel hd.1 hd.2
  · intro d hd p hp
    simp only [D0, Finset.mem_product, Finset.mem_range] at hd
    have := Finsupp.mem_support_iff.mp hp
    rw [R53.fib_apply hd.1] at this
    split_ifs at this with h
    · exact ⟨h.2.2, by rw [h.1]; exact hd.2⟩
    · exact absurd rfl this
  · intro d hd d' hd'
    simp only [D0, Finset.mem_product, Finset.mem_range] at hd hd'
    rw [R53.fib_apply hd.1]
    obtain ⟨a, b⟩ := d; obtain ⟨a', b'⟩ := d'
    simp only at hd hd' ⊢
    by_cases h : a = a' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := h; simp; omega
    · rw [if_neg, if_neg]
      · intro he; simp only [Prod.mk.injEq] at he; exact h he
      · intro h'; apply h; constructor <;> omega

/-! ### The certificate of a configuration -/

/-- An entry: a designated high position `d`, a high bitmask `H` (positions `enc`), a low bitmask `L`. -/
abbrev Ent := (ℕ × ℕ) × ℕ × ℕ

/-- The high positions of `q` selected by `H`. -/
def hiL (q : List ℕ) (H : ℕ) : List (ℕ × ℕ) := (highList q).filter fun p => H.testBit (enc p)

/-- The checks of one entry. -/
def entOK (q : List ℕ) (Ds : List (ℕ × ℕ)) (e : Ent) : Bool :=
  (decide (e.1.1 < 26) && decide (3 ≤ e.1.2) && decide (e.1.2 < qv q e.1.1)) &&
    e.2.1.testBit (enc e.1) &&
      Ds.all (fun d' => d' == e.1 || !e.2.1.testBit (enc d')) &&
        (xorList ((hiL q e.2.1).map vec) ^^^
          xorRange (fun l => if e.2.2.testBit l then vec (l / 3, l % 3) else 0) 78) == 0 &&
          xorList ((hiL q e.2.1).map wP) == 0

/-- The low pattern (`3` bits) of a low bitmask at the cusp `k`. -/
def pat (L k : ℕ) : ℕ := (L >>> (3 * k)) % 8

/-- The high orders `3, …, q_k - 1` at `c_k` of a high bitmask, shifted to bits `0, 1, …`. -/
def hwin (q : List ℕ) (H k : ℕ) : ℕ := ((H >>> (21 * k)) % 2 ^ qv q k) >>> 3

/-- One more than the largest high order at `c_k` selected by `H` (`0` if none). -/
def hdeg (q : List ℕ) (H k : ℕ) : ℕ := if hwin q H k = 0 then 0 else Nat.log2 (hwin q H k) + 4

/-- The degree needed at the cusps of `q`. -/
def aPart (q : List ℕ) (H : ℕ) : ℕ :=
  ((List.range 26).map fun k => if qv q k = 0 then 0 else max 4 (hdeg q H k)).sum

/-- The number of cusps `o + 2i` with `q = 0` whose low pattern differs from `s`. -/
def zc (q : List ℕ) (L o s : ℕ) : ℕ :=
  ((List.range 13).filter fun i => qv q (o + 2 * i) == 0 && pat L (o + 2 * i) != s).length

/-- The minimum of `zc q L o s` over `s < 8`. -/
def minZ (q : List ℕ) (L o : ℕ) : ℕ := (List.range 8).foldl (fun acc s => min acc (zc q L o s)) 13

/-- The count check for one combination. -/
def cntOK (q : List ℕ) (H L : ℕ) : Bool := decide (21 < aPart q H + minZ q L 0 + minZ q L 1)

/-- The `xor` of the selected entries of a list. -/
def xorSel : List Bool → List ℕ → ℕ
  | b :: bs, x :: xs => (if b then x else 0) ^^^ xorSel bs xs
  | _, _ => 0

/-- All lists of booleans of length `n`. -/
def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun l => [false :: l, true :: l]

theorem mem_allBools : ∀ l : List Bool, l ∈ allBools l.length := by
  intro l
  induction l with
  | nil => simp [allBools]
  | cons b l ih =>
    simp only [List.length_cons, allBools, List.mem_flatMap]
    exact ⟨l, ih, by cases b <;> simp⟩

/-- The count check for all non-empty combinations of entries. -/
def countAll (q : List ℕ) (ents : List Ent) : Bool :=
  (allBools ents.length).all fun cs =>
    !(cs.any id) || cntOK q (xorSel cs (ents.map fun e => e.2.1)) (xorSel cs (ents.map fun e => e.2.2))

/-- **The certificate check of a configuration.** -/
def jobOK (q : List ℕ) (ents : List Ent) (cert : List (ℕ × ℕ)) : Bool :=
  decide (ents.map Prod.fst).Nodup && ents.all (entOK q (ents.map Prod.fst)) &&
    checkIndep (((highList q).filter fun p => !((ents.map Prod.fst).contains p)).map wP) cert &&
      countAll q ents

/-! ### Soundness of the certificate -/

/-- The entry data of a designated position. -/
def entOf : List Ent → ℕ × ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | e :: es, d => if e.1 = d then e.2 else entOf es d

theorem entOf_mem : ∀ (ents : List Ent) (d : ℕ × ℕ), d ∈ ents.map Prod.fst →
    (d, entOf ents d) ∈ ents := by
  intro ents d hd
  induction ents with
  | nil => simp at hd
  | cons e es ih =>
    simp only [entOf]
    by_cases h : e.1 = d
    · rw [if_pos h, ← h]; exact List.mem_cons_self
    · rw [if_neg h]
      simp only [List.map_cons, List.mem_cons] at hd
      rcases hd with hd | hd
      · exact absurd hd.symm h
      · exact List.mem_cons_of_mem _ (ih hd)

/-- The high part `κ_d` of the relation of the entry at `d`. -/
noncomputable def kap (q : List ℕ) (ents : List Ent) (d : ℕ × ℕ) : ℕ × ℕ →₀ ZMod 2 :=
  lsF (hiL q (entOf ents d).1)

/-- The relation `R_d = κ_d + lowF L` of the entry at `d`. -/
noncomputable def relD (q : List ℕ) (ents : List Ent) (d : ℕ × ℕ) : ℕ × ℕ →₀ ZMod 2 :=
  kap q ents d + lowF (entOf ents d).2

theorem hiL_nodup (q : List ℕ) (H : ℕ) : (hiL q H).Nodup := (highList_nodup q).filter _

theorem mem_hiL (q : List ℕ) (H : ℕ) (p : ℕ × ℕ) :
    p ∈ hiL q H ↔ p ∈ HighSet q ∧ H.testBit (enc p) = true := by
  rw [hiL, List.mem_filter, mem_highList]

theorem kap_apply (q : List ℕ) (ents : List Ent) (d p : ℕ × ℕ) :
    kap q ents d p = if p ∈ hiL q (entOf ents d).1 then 1 else 0 := by
  rw [kap, lsF_apply _ (hiL_nodup _ _)]

theorem enc_inj {p p' : ℕ × ℕ} (h : p.2 < 21) (h' : p'.2 < 21) (he : enc p = enc p') : p = p' := by
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
  simp only [enc] at he h h'
  ext <;> simp <;> omega

section sound

variable {q : List ℕ} {ents : List Ent} {cert : List (ℕ × ℕ)}

theorem ents_ok (h : jobOK q ents cert = true) :
    (ents.map Prod.fst).Nodup ∧ (∀ e ∈ ents, entOK q (ents.map Prod.fst) e = true) ∧
      checkIndep (((highList q).filter fun p => !((ents.map Prod.fst).contains p)).map wP) cert = true ∧
        countAll q ents = true := by
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem entOK_spec {Ds : List (ℕ × ℕ)} {e : Ent} (h : entOK q Ds e = true) :
    e.1 ∈ HighSet q ∧ e.2.1.testBit (enc e.1) = true ∧
      (∀ d' ∈ Ds, d' ≠ e.1 → e.2.1.testBit (enc d') = false) ∧
        xorList ((hiL q e.2.1).map vec) ^^^
          xorRange (fun l => if e.2.2.testBit l then vec (l / 3, l % 3) else 0) 78 = 0 ∧
          xorList ((hiL q e.2.1).map wP) = 0 := by
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨h1, h2, h3⟩, h4, fun d' hd' hne => ?_, h6, h7⟩
  rcases h5 d' hd' with h | h
  · exact absurd h hne
  · exact h

theorem entry_of_mem (h : jobOK q ents cert = true) {d : ℕ × ℕ} (hd : d ∈ ents.map Prod.fst) :
    d ∈ HighSet q ∧ (entOf ents d).1.testBit (enc d) = true ∧
      (∀ d' ∈ ents.map Prod.fst, d' ≠ d → (entOf ents d).1.testBit (enc d') = false) ∧
        xorList ((hiL q (entOf ents d).1).map vec) ^^^
          xorRange (fun l => if (entOf ents d).2.testBit l then vec (l / 3, l % 3) else 0) 78 = 0 ∧
          xorList ((hiL q (entOf ents d).1).map wP) = 0 :=
  entOK_spec ((ents_ok h).2.1 _ (entOf_mem ents d hd))

theorem kap_rel (h : jobOK q ents cert = true) {d : ℕ × ℕ} (hd : d ∈ ents.map Prod.fst) :
    Finsupp.linearCombination (ZMod 2) w (kap q ents d) = 0 := by
  rw [kap, lc_lsF (u := w) wP (fun _ => rfl), (entry_of_mem h hd).2.2.2.2, bv_zero]

theorem relD_rel (h : jobOK q ents cert = true) {d : ℕ × ℕ} (hd : d ∈ ents.map Prod.fst) :
    Finsupp.linearCombination (ZMod 2) v (relD q ents d) = 0 := by
  rw [relD, map_add, kap, lc_lsF (u := v) vec (fun _ => rfl), lc_lowF, ← bv_xor,
    (entry_of_mem h hd).2.2.2.1, bv_zero]

theorem kap_supp (q : List ℕ) (ents : List Ent) (d : ℕ × ℕ) : ↑(kap q ents d).support ⊆ HighSet q := by
  intro p hp
  have := support_lsF _ hp
  exact ((mem_hiL _ _ _).mp this).1

theorem kap_delta (h : jobOK q ents cert = true) {d d' : ℕ × ℕ} (hd : d ∈ ents.map Prod.fst)
    (hd' : d' ∈ ents.map Prod.fst) : kap q ents d d' = if d = d' then 1 else 0 := by
  have E := entry_of_mem h hd
  have E' := entry_of_mem h hd'
  rw [kap_apply]
  by_cases hdd : d = d'
  · subst hdd; rw [if_pos ((mem_hiL _ _ _).mpr ⟨E.1, E.2.1⟩), if_pos rfl]
  · rw [if_neg hdd, if_neg]
    intro hm
    have hb := ((mem_hiL _ _ _).mp hm).2
    rw [E.2.2.1 d' hd' (Ne.symm hdd)] at hb
    exact Bool.false_ne_true hb

theorem highIndep (h : jobOK q ents cert = true) :
    LinearIndepOn (ZMod 2) w (HighSet q \ ↑(ents.map Prod.fst).toFinset) := by
  have := linearIndepOn_of_check wP _ cert (ents_ok h).2.2.1
  have e : {p | p ∈ (highList q).filter fun p => !((ents.map Prod.fst).contains p)} =
      HighSet q \ ↑(ents.map Prod.fst).toFinset := by
    ext p
    simp only [List.mem_filter, mem_highList, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, Set.mem_setOf_eq, Set.mem_diff, Finset.mem_coe, List.mem_toFinset]
  rw [e] at this
  exact this

/-- The sum over the designated positions is the sum over the entries. -/
theorem sum_D_eq {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → ℕ × ℕ → M) :
    ∀ ents : List Ent, (ents.map Prod.fst).Nodup →
      ∑ d ∈ (ents.map Prod.fst).toFinset, f d (entOf ents d) = (ents.map fun e => f e.1 e.2).sum := by
  intro ents hnd
  induction ents with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnd' := hnd
    simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
    rw [Finset.sum_insert (by simpa using hnd'.1)]
    simp only [entOf, ite_true]
    congr 1
    rw [← ih hnd'.2]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : e.1 ≠ d := by
      intro he; apply hnd'.1; rw [he]; simpa using hd
    simp [this]

theorem b2z_testBit_xorSel (i : ℕ) : ∀ (cs : List Bool) (xs : List ℕ), cs.length = xs.length →
    b2z ((xorSel cs xs).testBit i) =
      ((List.zip cs xs).map fun t => (if t.1 then (1 : ZMod 2) else 0) * b2z (t.2.testBit i)).sum := by
  intro cs
  induction cs with
  | nil => intro xs _; simp [xorSel, b2z]
  | cons b bs ih =>
    intro xs hl
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [xorSel, Nat.testBit_xor, b2z_xor, List.zip_cons_cons, List.map_cons, List.sum_cons,
        ih xs hl]
      congr 1
      cases b <;> simp [b2z]

end sound

/-! ### Auxiliary facts -/

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

theorem bits_eq (a : ZMod 2) (u u' : Bool) (h1 : 0 = a + b2z u) (h2 : 0 = a + b2z u') : u = u' := by
  revert h1 h2
  rcases zmod2_cases a with rfl | rfl <;> cases u <;> cases u' <;> decide

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem filter_length_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases hp : p n <;> simp [hp]

theorem foldl_min_le (f : ℕ → ℕ) : ∀ (l : List ℕ) (init : ℕ),
    l.foldl (fun acc s => min acc (f s)) init ≤ init ∧
      ∀ s ∈ l, l.foldl (fun acc s => min acc (f s)) init ≤ f s := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (min init (f a))
    refine ⟨le_trans h1 (min_le_left _ _), fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 s hs

theorem minZ_le (q : List ℕ) (L o s : ℕ) (hs : s < 8) : minZ q L o ≤ zc q L o s :=
  (foldl_min_le _ _ _).2 s (List.mem_range.mpr hs)

theorem testBit_pat (L k j : ℕ) (hj : j < 3) : (pat L k).testBit j = L.testBit (3 * k + j) := by
  rw [pat, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem pat_eq {L k k' : ℕ} (h : ∀ j < 3, L.testBit (3 * k + j) = L.testBit (3 * k' + j)) :
    pat L k = pat L k' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 3
  · rw [testBit_pat _ _ _ hj, testBit_pat _ _ _ hj, h j hj]
  · rw [pat, pat, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow]
    simp [hj]

theorem pat_lt (L k : ℕ) : pat L k < 8 := Nat.mod_lt _ (by norm_num)

theorem testBit_hwin (q : List ℕ) (H k i : ℕ) :
    (hwin q H k).testBit i = (decide (3 + i < qv q k) && H.testBit (21 * k + (3 + i))) := by
  rw [hwin, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem b2z_one {a : Bool} : b2z a = 1 ↔ a = true := by cases a <;> decide

theorem b2z_zero {a : Bool} : b2z a = 0 ↔ a = false := by cases a <;> decide

/-! ### The main reduction -/

set_option maxHeartbeats 2000000 in
/-- **Soundness of the certificate of a configuration**: if `jobOK q ents cert`, then the jets are independent at
every `m` of degree `21` with a zero in each parity class that is covered by `q`. -/
theorem indep_of_jobOK {q : List ℕ} {ents : List Ent} {cert : List (ℕ × ℕ)}
    (h : jobOK q ents cert = true) (m : ℕ → ℕ) (hsum : ∑ k ∈ Finset.range 26, m k = 21)
    (he : ∃ k < 26, k % 2 = 0 ∧ m k = 0) (ho : ∃ k < 26, k % 2 = 1 ∧ m k = 0)
    (ha : ∀ k < 26, qv q k ≠ 0 → 4 ≤ m k) (hb : ∀ k < 26, 4 ≤ m k → m k ≤ qv q k) : Indep m := by
  classical
  obtain ⟨hnd, hent, hcert, hcount⟩ := ents_ok h
  rw [Indep, linearIndepOn_iff]
  intro x hx hrel
  rw [Finsupp.mem_supported] at hx
  have hxX : ∀ p, x p ≠ 0 → p.1 < 26 ∧ p.2 < m p.1 := fun p hp => hx (Finsupp.mem_support_iff.mpr hp)
  have hDmem : ∀ d ∈ (ents.map Prod.fst).toFinset, d ∈ ents.map Prod.fst :=
    fun d hd => List.mem_toFinset.mp hd
  -- Step 1: the `P`-images
  have hP : Finsupp.linearCombination (ZMod 2) w x = 0 := by
    have := congrArg PLin hrel
    rw [Finsupp.apply_linearCombination, map_zero] at this
    have e : (PLin ∘ v) = w := by funext p; exact PLin_v p
    rwa [e] at this
  -- Step 2: the high part
  set xh := x.filter (fun p => 3 ≤ p.2) with hxh
  have hxh_supp : ↑xh.support ⊆ HighSet q := by
    intro p hp
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hp
    obtain ⟨hp1, hp3⟩ := hp
    obtain ⟨hk, hj⟩ := hx hp1
    exact ⟨hk, hp3, lt_of_lt_of_le hj (hb _ hk (by omega))⟩
  have hPh : Finsupp.linearCombination (ZMod 2) w xh = 0 := by
    have e := Finsupp.filter_add_filter_not x (fun p => 3 ≤ p.2)
    have hl : Finsupp.linearCombination (ZMod 2) w (x.filter fun p => ¬ 3 ≤ p.2) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finsupp.support_filter, Finset.mem_filter] at hp
      obtain ⟨a, b⟩ := p
      simp only [w, wP_low a b (by simp only at hp; omega), bv_zero, smul_zero]
    rw [← e, map_add, hl, add_zero] at hP
    exact hP
  -- Step 3: the deletion lemma for the `P`-images of the high part
  have hdel : xh = ∑ d ∈ (ents.map Prod.fst).toFinset, xh d • kap q ents d :=
    eq_sum_of_linearIndepOn_diff _ (kap q ents) (highIndep h) (fun d hd => kap_rel h (hDmem d hd))
      (fun d _ => kap_supp q ents d)
      (fun d hd d' hd' => kap_delta h (hDmem d hd) (hDmem d' hd')) xh hxh_supp hPh
  have hxhd : ∀ d ∈ (ents.map Prod.fst).toFinset, xh d = x d := fun d hd =>
    Finsupp.filter_apply_pos (fun p : ℕ × ℕ => 3 ≤ p.2) x (entry_of_mem h (hDmem d hd)).1.2.1
  have hkap_low : ∀ d p, p.2 < 3 → kap q ents d p = 0 := by
    intro d p hp
    by_contra hne
    have := kap_supp q ents d (Finsupp.mem_support_iff.mpr hne)
    exact absurd this.2.1 (by omega)
  -- the high values of `x`
  have hxhigh : ∀ p, 3 ≤ p.2 → x p = ∑ d ∈ (ents.map Prod.fst).toFinset, x d * kap q ents d p := by
    intro p hp
    have e1 : x p = xh p := (Finsupp.filter_apply_pos (fun p : ℕ × ℕ => 3 ≤ p.2) x hp).symm
    rw [e1, hdel, Finset.sum_apply']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, hxhd d hd]
  -- Step 4: `y = x - ∑ x_d R_d`
  set y := x - ∑ d ∈ (ents.map Prod.fst).toFinset, x d • relD q ents d with hy
  have hyrel : Finsupp.linearCombination (ZMod 2) v y = 0 := by
    rw [hy, map_sub, hrel, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_zero (fun d hd => by rw [relD_rel h (hDmem d hd), smul_zero]), sub_zero]
  have hyv : ∀ p, y p = (if p.2 < 3 then x p else 0) -
      ∑ d ∈ (ents.map Prod.fst).toFinset, x d * lowF (entOf ents d).2 p := by
    intro p
    rw [hy, Finsupp.sub_apply, Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul, relD, Finsupp.add_apply, mul_add,
      Finset.sum_add_distrib]
    split_ifs with hp
    · rw [Finset.sum_eq_zero (fun d _ => by rw [hkap_low d p hp, mul_zero]), zero_add]
    · rw [hxhigh p (by omega)]; ring
  have hysupp : ↑y.support ⊆ LowSet := by
    intro p hp
    have hne := Finsupp.mem_support_iff.mp hp
    by_contra hn
    apply hne
    rw [hyv, Finset.sum_eq_zero (fun d _ => by rw [lowF_low _ p hn, mul_zero]), sub_zero]
    split_ifs with h3
    · by_contra hx0
      exact hn ⟨(hxX p hx0).1, h3⟩
    · rfl
  -- Step 5: the low deletion lemma
  have hlow := low_eq y hysupp hyrel
  have hylow : ∀ k j, k < 26 → j < 3 → y (k, j) = y (k % 2, j) := by
    intro k j hk hj
    have e := DFunLike.congr_fun hlow (k, j)
    rw [e, Finset.sum_apply', Finset.sum_eq_single (k % 2, j)]
    · rw [Finsupp.smul_apply, R53.fib_apply (Nat.mod_lt _ (by norm_num)), if_pos ⟨rfl, rfl, hk⟩,
        smul_eq_mul, mul_one]
    · intro d hd hne
      simp only [D0, Finset.mem_product, Finset.mem_range] at hd
      rw [Finsupp.smul_apply, R53.fib_apply hd.1, if_neg, smul_zero]
      rintro ⟨h1, h2, -⟩
      obtain ⟨d1, d2⟩ := d
      simp only at h1 h2
      exact hne (by rw [← h1, ← h2])
    · intro hn
      exact absurd (by simp only [D0, Finset.mem_product, Finset.mem_range]; omega) hn
  -- the low values of `x`
  have hxlow : ∀ k j, k < 26 → j < 3 → x (k, j) = y (k % 2, j) +
      ∑ d ∈ (ents.map Prod.fst).toFinset, x d * b2z ((entOf ents d).2.testBit (3 * k + j)) := by
    intro k j hk hj
    have := hyv (k, j)
    rw [if_pos hj, hylow k j hk hj] at this
    simp only [lowF_apply, if_pos (And.intro hk hj)] at this
    rw [this]; ring
  -- the combination
  set cs := ents.map fun e => decide (x e.1 = 1) with hcs
  have hcsl : cs.length = (ents.map fun e => e.2.1).length := by simp [hcs]
  have hcsl' : cs.length = (ents.map fun e => e.2.2).length := by simp [hcs]
  have hsel : ∀ (g : ℕ × ℕ → ℕ) (i : ℕ),
      ∑ d ∈ (ents.map Prod.fst).toFinset, x d * b2z ((g (entOf ents d)).testBit i) =
        b2z ((xorSel cs (ents.map fun e => g e.2)).testBit i) := by
    intro g i
    rw [sum_D_eq (fun d e => x d * b2z ((g e).testBit i)) ents hnd,
      b2z_testBit_xorSel i cs _ (by simp [hcs]), hcs, List.zip_map', List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp]
    rcases zmod2_cases (x e.1) with h0 | h1
    · simp [h0]
    · simp [h1]
  -- the zeros of `m`
  obtain ⟨ke, hke, hke2, hmke⟩ := he
  obtain ⟨ko, hko, hko2, hmko⟩ := ho
  have hx0 : ∀ k j, k < 26 → m k = 0 → x (k, j) = 0 := by
    intro k j hk hm
    by_contra hne
    have := (hxX _ hne).2
    simp only at this; omega
  by_cases hany : cs.any id = true
  · -- Case B: some `x_d ≠ 0`; the count check gives a contradiction
    exfalso
    have hmem : cs ∈ allBools ents.length := by
      have := mem_allBools cs; rwa [show cs.length = ents.length by simp [hcs]] at this
    have hcnt := List.all_eq_true.mp hcount cs hmem
    rw [hany] at hcnt
    simp only [Bool.not_true, Bool.false_or, cntOK, decide_eq_true_eq] at hcnt
    set Hc := xorSel cs (ents.map fun e => e.2.1) with hHc
    set Lc := xorSel cs (ents.map fun e => e.2.2) with hLc
    -- high values through `Hc`
    have hxH : ∀ p ∈ HighSet q, x p = b2z (Hc.testBit (enc p)) := by
      intro p hp
      rw [hxhigh p hp.2.1, ← hsel (fun e => e.1) (enc p)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [kap_apply]
      by_cases hb' : (entOf ents d).1.testBit (enc p) = true
      · rw [if_pos ((mem_hiL _ _ _).mpr ⟨hp, hb'⟩), hb']; rfl
      · rw [if_neg (fun hm => hb' ((mem_hiL _ _ _).mp hm).2)]
        simp only [Bool.not_eq_true] at hb'
        rw [hb']; rfl
    -- low values through `Lc`
    have hxL : ∀ k j, k < 26 → j < 3 → x (k, j) = y (k % 2, j) + b2z (Lc.testBit (3 * k + j)) := by
      intro k j hk hj
      rw [hxlow k j hk hj, hsel (fun e => e.2) (3 * k + j)]
    -- (i) the degree at the cusps of `q`
    have hA : aPart q Hc ≤ ∑ k ∈ Finset.range 26, if qv q k = 0 then 0 else m k := by
      rw [aPart, lsum_range]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      split_ifs with hq
      · exact le_refl 0
      · refine max_le (ha k hk hq) ?_
        unfold hdeg
        split_ifs with h0
        · exact Nat.zero_le _
        · have hlt : hwin q Hc k < 2 ^ (m k - 3) := by
            refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
            rw [testBit_hwin]
            by_contra hbit
            simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hbit
            have hp : (k, 3 + i) ∈ HighSet q := ⟨hk, by simp, hbit.1⟩
            have hxv := hxH _ hp
            rw [show enc (k, 3 + i) = 21 * k + (3 + i) by rfl, hbit.2] at hxv
            have hne : x (k, 3 + i) ≠ 0 := by rw [hxv]; decide
            have := (hxX _ hne).2
            simp only at this
            have := ha k hk hq
            omega
          have := (Nat.log2_lt h0).mpr hlt
          have := ha k hk hq
          omega
    -- (ii) the count at the cusps with `q = 0`
    have hbit : ∀ k k0, k < 26 → k0 < 26 → k % 2 = k0 % 2 → m k = 0 → m k0 = 0 →
        pat Lc k = pat Lc k0 := by
      intro k k0 hk hk0 hpar hm hm0
      apply pat_eq
      intro j hj
      have e1 := hxL k j hk hj
      have e2 := hxL k0 j hk0 hj
      rw [hx0 _ _ hk hm] at e1
      rw [hx0 _ _ hk0 hm0, ← hpar] at e2
      exact bits_eq _ _ _ e1 e2
    have hZ : ∀ o, o < 2 → ∀ k0, k0 < 26 → k0 % 2 = o → m k0 = 0 →
        minZ q Lc o ≤ ∑ i ∈ Finset.range 13, if qv q (o + 2 * i) = 0 then m (o + 2 * i) else 0 := by
      intro o ho k0 hk0 hk0o hm0
      refine le_trans (minZ_le q Lc o (pat Lc k0) (pat_lt _ _)) ?_
      rw [zc, filter_length_range]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hq : qv q (o + 2 * i) = 0
      · rw [if_pos hq]
        by_cases hm : m (o + 2 * i) = 0
        · have := hbit (o + 2 * i) k0 (by omega) hk0 (by omega) hm hm0
          simp [hq, this]
        · split_ifs <;> omega
      · rw [if_neg hq]
        simp [hq]
    -- (iii) the total degree
    have h0 := hZ 0 (by norm_num) ke hke hke2 hmke
    have h1 := hZ 1 (by norm_num) ko hko hko2 hmko
    have hpar : ∀ B : ℕ → ℕ, ∑ k ∈ Finset.range 26, B k =
        (∑ i ∈ Finset.range 13, B (0 + 2 * i)) + ∑ i ∈ Finset.range 13, B (1 + 2 * i) := by
      intro B; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
    have hB := hpar (fun k => if qv q k = 0 then m k else 0)
    have hm2 : ∑ k ∈ Finset.range 26, m k = (∑ k ∈ Finset.range 26, if qv q k = 0 then 0 else m k) +
        ∑ k ∈ Finset.range 26, (if qv q k = 0 then m k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    omega
  · -- Case A: all `x_d = 0`, so `x` is a fibre combination vanishing at `ke` and `ko`
    have hxd : ∀ d ∈ (ents.map Prod.fst).toFinset, x d = 0 := by
      intro d hd
      have hd' := hDmem d hd
      rcases zmod2_cases (x d) with h0 | h1
      · exact h0
      · exfalso; apply hany
        rw [List.any_eq_true]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
        exact ⟨decide (x e.1 = 1), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [h1]⟩
    have hyx : y = x := by
      rw [hy, Finset.sum_eq_zero (fun d hd => by rw [hxd d hd, zero_smul]), sub_zero]
    have hy0 : ∀ d ∈ D0, y d = 0 := by
      intro d hd
      simp only [D0, Finset.mem_product, Finset.mem_range] at hd
      obtain ⟨o, j⟩ := d
      simp only at hd
      rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
      · have := hylow ke j hke hd.2
        rw [hke2, hyx, hx0 ke j hke hmke] at this
        rw [hyx]; exact this.symm
      · have := hylow ko j hko hd.2
        rw [hko2, hyx, hx0 ko j hko hmko] at this
        rw [hyx]; exact this.symm
    rw [← hyx, hlow, Finset.sum_eq_zero (fun d hd => by rw [hy0 d hd, zero_smul])]

/-! ### The configurations (as codes in base `32`) -/

/-- The code of a list in base `32`. -/
def encode (l : List ℕ) : ℕ := l.foldr (fun x c => x + 32 * c) 0

/-- The configuration of a code (`26` digits in base `32`). -/
def decode (c : ℕ) : List ℕ := (List.range 26).map fun k => (c >>> (5 * k)) % 32

theorem encode_digit : ∀ (l : List ℕ), (∀ x ∈ l, x < 32) → ∀ k,
    (encode l >>> (5 * k)) % 32 = l.getD k 0 := by
  intro l
  induction l with
  | nil => intro _ k; simp [encode]
  | cons x t ih =>
    intro h k
    have hx : x < 32 := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [encode, List.foldr_cons] at ht ⊢
    rcases k with _ | k
    · simp only [Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
      omega
    · rw [List.getD_cons_succ, ← ht k, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 5 * (k + 1) = 5 + 5 * k by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem decode_encode (l : List ℕ) (hl : l.length = 26) (h : ∀ x ∈ l, x < 32) :
    decode (encode l) = l := by
  apply List.ext_getElem (by simp [decode, hl])
  intro n h1 h2
  simp only [decode, List.getElem_map, List.getElem_range]
  rw [encode_digit l h n, List.getD_eq_getElem _ _ h2]

/-- The codes of the lists of length `n`, entries `0` or in `[4, cap]`, sum `b`. -/
def tailsC : ℕ → ℕ → ℕ → List ℕ
  | 0, b, _ => if b = 0 then [0] else []
  | n + 1, b, cap => (tailsC n b cap).map (fun c => 0 + 32 * c) ++
      (List.range' 4 (cap - 3)).flatMap fun a => if a ≤ b then (tailsC n (b - a) cap).map (fun c => a + 32 * c) else []

theorem mem_tailsC (cap : ℕ) : ∀ (l : List ℕ) (b : ℕ), (∀ x ∈ l, x = 0 ∨ (4 ≤ x ∧ x ≤ cap)) →
    l.sum = b → encode l ∈ tailsC l.length b cap := by
  intro l
  induction l with
  | nil => intro b _ hb; simp [tailsC, encode, ← hb]
  | cons x t ih =>
    intro b hx hb
    have ht := ih (b - x) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (by simp only [List.sum_cons] at hb; omega)
    simp only [List.length_cons, tailsC, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range', encode, List.foldr_cons]
    rcases hx x List.mem_cons_self with h0 | ⟨h4, hc⟩
    · subst h0
      left
      exact ⟨encode t, by simpa using ht, rfl⟩
    · right
      refine ⟨x, ⟨x - 4, by omega, by omega⟩, ?_⟩
      have hxb : x ≤ b := by simp only [List.sum_cons] at hb; omega
      rw [if_pos hxb]
      exact List.mem_map.mpr ⟨encode t, ht, rfl⟩

/-- **The configurations** (codes): the zero configuration, and `a :: tl` with `a ∈ [4, 21]` (the value at
`c₀`, a maximal value) and `tl` of length `25`, entries `0` or in `[4, a]`, sum `21 - a`. -/
def confsC : List ℕ :=
  encode (List.replicate 26 0) :: (List.range' 4 18).flatMap fun a => (tailsC 25 (21 - a) a).map (fun c => a + 32 * c)

/-- The certificate checks of a list of configurations (codes). -/
def checkJobsC : List ℕ → List (List Ent × List (ℕ × ℕ)) → Bool
  | [], _ => true
  | q :: qs, c :: cs => jobOK (decode q) c.1 c.2 && checkJobsC qs cs
  | _ :: _, [] => false

theorem checkJobsC_spec : ∀ (qs : List ℕ) (cs : List (List Ent × List (ℕ × ℕ))),
    checkJobsC qs cs = true → ∀ q ∈ qs, ∃ ents cert, jobOK (decode q) ents cert = true := by
  intro qs
  induction qs with
  | nil => intro cs _ q hq; simp at hq
  | cons q qs ih =>
    intro cs h q' hq'
    cases cs with
    | nil => simp [checkJobsC] at h
    | cons c cs =>
      simp only [checkJobsC, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨c.1, c.2, h.1⟩
      · exact ih cs h.2 q' hq'

end Paper57.Stage3.Cert2.G53
