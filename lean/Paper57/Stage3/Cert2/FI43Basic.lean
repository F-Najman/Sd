import Paper57.Stage3.Cert.GF2
import Paper57.Stage3.Cert2.Data43G

/-!
# Paper 57, Stage 3, track G: the formal immersion at `(16, 43)` on the rational cusps, statement and reduction

Manuscript `Overleaf manuscript` d0a14d8, `prop:cusps` at `p = 43` (`lem:fi` on `X_H = X₁(43)`, `H` trivial, key
`16`); archive `degree16/formal_immersion.json` (`N=43 degree=16 status=PASS rank_cap6=53`), maps of
`degree16/run_fi.py` line 4 (`(43, 21, '2', '3,5,7', 'combined')`). Data: `Data43G.lean`.

Same scheme as `FI53Basic.lean` (track G, `prop:53`), with `21` cusps, orders `< 16`, degree `16`, and low level
`2`: the jets of order `< 2` at the `21` cusps have exactly one relation, the sum `fib1` of the order-`1` jets over
all cusps (kernel: the relation and the independence of the other `41` low jets, `lowIndep`), which has degree
`42 > 16`, so a degree-`16` divisor never contains it (there is always a cusp with `m_k = 0`). `P` (`pcol43`) maps
`𝔽₂^684` to `𝔽₂^12` and kills the low jets. A configuration `q` (values `0` or `≥ 3`) covers `m` if
`q_k ≠ 0 ⇔ m_k ≥ 3` and `m_k ≤ q_k` there; its certificate (`jobOK`): entries `(d, H, L)` (relations
`κ_d + lowF L`), an independence certificate of the `P`-images of the other high positions, and the count check
`16 < ∑_{q_k ≠ 0} max(3, hdeg_k) + min_s #{k : q_k = 0, pattern_k ≠ s}` for every non-empty set of entries.
`indep_of_jobOK` proves the criterion at every covered `m` of degree `16`.
-/

namespace Paper57.Stage3.Cert2.G43

open Paper57.Stage3.Cert

/-- The jet (bitmask) at a position. -/
def vec (q : ℕ × ℕ) : ℕ := (cols43G.getD q.1 []).getD q.2 0

/-- The jet at a position, in `𝔽₂^(ℕ)`. -/
def v (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (vec q)

/-- The positions of `∑_{k<21} m_k c_k`. -/
def XSet (m : ℕ → ℕ) : Set (ℕ × ℕ) := {q | q.1 < 21 ∧ q.2 < m q.1}

/-- **The criterion of `lem:fi`** at `∑ m_k c_k`: the jets at its positions are independent. -/
def Indep (m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) v (XSet m)

/-! ### The projection `P` -/

/-- Column `l` of `P`. -/
def pimg (l : ℕ) : ℕ := pcol43.getD l 0

/-- `P x` for a bitmask `x` (bits `< 684`). -/
def pnat (x : ℕ) : ℕ := xorRange (fun l => if x.testBit l then pimg l else 0) 684

/-- `P` as a linear map on `𝔽₂^(ℕ)`. -/
noncomputable def PLin : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun f := ∑ l ∈ Finset.range 684, f l • bv (pimg l)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

set_option maxRecDepth 20000 in
theorem PLin_bv (x : ℕ) : PLin (bv x) = bv (pnat x) := by
  show ∑ l ∈ Finset.range 684, bv x l • bv (pimg l) = _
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
def wP (q : ℕ × ℕ) : ℕ := (wtab43.getD q.1 []).getD q.2 0

/-- Kernel check of the tables: lengths, `wP = P ∘ vec`, and `P` kills the low jets. -/
def tabCheck : Bool :=
  cols43G.length == 21 && wtab43.length == 21 &&
    (List.range 21).all fun k => (cols43G.getD k []).length == 16 && (wtab43.getD k []).length == 16 &&
      (List.range 16).all fun j => wP (k, j) == pnat (vec (k, j)) && (decide (2 ≤ j) || wP (k, j) == 0)

theorem tabCheck_true : tabCheck = true := by decide +kernel

theorem tab_facts : cols43G.length = 21 ∧ wtab43.length = 21 ∧ ∀ k < 21,
    (cols43G.getD k []).length = 16 ∧ (wtab43.getD k []).length = 16 ∧
      ∀ j < 16, wP (k, j) = pnat (vec (k, j)) ∧ (2 ≤ j ∨ wP (k, j) = 0) := by
  have h := tabCheck_true
  simp only [tabCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 k hk
  exact ⟨h4, h5, fun j hj => h6 j hj⟩

theorem vec_out (k j : ℕ) (h : ¬ (k < 21 ∧ j < 16)) : vec (k, j) = 0 ∧ wP (k, j) = 0 := by
  obtain ⟨h1, h2, h3⟩ := tab_facts
  by_cases hk : k < 21
  · have hj : 16 ≤ j := by omega
    obtain ⟨h4, h5, -⟩ := h3 k hk
    simp only [vec, wP]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [vec, wP]
    rw [List.getD_eq_default cols43G _ (by omega), List.getD_eq_default wtab43 _ (by omega)]
    simp

theorem wP_eq (q : ℕ × ℕ) : wP q = pnat (vec q) := by
  obtain ⟨k, j⟩ := q
  by_cases h : k < 21 ∧ j < 16
  · exact ((tab_facts.2.2 k h.1).2.2 j h.2).1
  · obtain ⟨h1, h2⟩ := vec_out k j h
    rw [h1, h2, pnat_zero]

theorem wP_low (k j : ℕ) (hj : j < 2) : wP (k, j) = 0 := by
  by_cases h : k < 21 ∧ j < 16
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
def HighSet (q : List ℕ) : Set (ℕ × ℕ) := {p | p.1 < 21 ∧ 2 ≤ p.2 ∧ p.2 < qv q p.1}

/-- The high positions of a configuration, as a list. -/
def highList (q : List ℕ) : List (ℕ × ℕ) :=
  (List.range 21).flatMap fun k => ((List.range (qv q k)).filter fun j => decide (2 ≤ j)).map fun j => (k, j)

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
def LowSet : Set (ℕ × ℕ) := {p | p.1 < 21 ∧ p.2 < 2}

/-- The encoding of a position in the high bitmasks. -/
def enc (p : ℕ × ℕ) : ℕ := 16 * p.1 + p.2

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

/-- The low vector of a low bitmask (bit `2k + j` ↦ position `(k, j)`). -/
noncomputable def lowF (L : ℕ) : ℕ × ℕ →₀ ZMod 2 :=
  ∑ l ∈ Finset.range 42, if L.testBit l then Finsupp.single (l / 2, l % 2) 1 else 0

theorem lowF_apply (L k j : ℕ) :
    lowF L (k, j) = if k < 21 ∧ j < 2 then b2z (L.testBit (2 * k + j)) else 0 := by
  unfold lowF
  rw [Finset.sum_apply']
  split_ifs with h
  · rw [Finset.sum_eq_single (2 * k + j)]
    · have e1 : (2 * k + j) / 2 = k := by omega
      have e2 : (2 * k + j) % 2 = j := by omega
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
    bv (xorRange (fun l => if L.testBit l then vec (l / 2, l % 2) else 0) 42) := by
  rw [lowF, map_sum, bv_xorRange]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Finsupp.linearCombination_single, v, bv_zero]

theorem lowF_low (L : ℕ) (p : ℕ × ℕ) (hp : p ∉ LowSet) : lowF L p = 0 := by
  obtain ⟨k, j⟩ := p
  rw [lowF_apply, if_neg]
  exact hp

/-! ### Low jets: the relation `fib1` is the only relation -/

/-- The designated low position `(0, 1)`. -/
def D0 : Finset (ℕ × ℕ) := {((0 : ℕ), (1 : ℕ))}

/-- The other low positions, as a list. -/
def lowList : List (ℕ × ℕ) :=
  ((List.range 21).flatMap fun k => (List.range 2).map fun j => (k, j)).filter fun p => p != (0, 1)

/-- The relation of the low jets: the sum of the order-`1` jets over the `21` cusps. -/
noncomputable def fib1 : ℕ × ℕ →₀ ZMod 2 := ∑ k ∈ Finset.range 21, Finsupp.single (k, 1) 1

theorem fib1_apply (q : ℕ × ℕ) : fib1 q = if q.2 = 1 ∧ q.1 < 21 then 1 else 0 := by
  obtain ⟨k, j⟩ := q
  unfold fib1
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  split_ifs with h
  · obtain ⟨rfl, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb h'.1
    · intro hk'; simp at hk'; omega
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    simp at hb
    exact h ⟨rfl, hb⟩

/-- Kernel check: the low certificate and the relation `fib1`. -/
def lowCheck : Bool :=
  checkIndep (lowList.map vec) lowcert43 && xorRange (fun k => vec (k, 1)) 21 == 0

theorem lowCheck_true : lowCheck = true := by decide +kernel

theorem lowIndep : LinearIndepOn (ZMod 2) v (LowSet \ ↑D0) := by
  have h := lowCheck_true
  simp only [lowCheck, Bool.and_eq_true] at h
  have := linearIndepOn_of_check vec lowList lowcert43 h.1
  have e : {q | q ∈ lowList} = LowSet \ ↑D0 := by
    ext ⟨k, j⟩
    simp only [lowList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq, Set.mem_setOf_eq, LowSet, D0, Set.mem_diff, Finset.coe_singleton,
      Set.mem_singleton_iff, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨k', hk', j', hj', rfl, rfl⟩, hne⟩; exact ⟨⟨hk', hj'⟩, hne⟩
    · rintro ⟨⟨hk, hj⟩, hne⟩; exact ⟨⟨k, hk, j, hj, rfl, rfl⟩, hne⟩
  rw [e] at this
  exact this

theorem fib1_rel : Finsupp.linearCombination (ZMod 2) v fib1 = 0 := by
  have h := lowCheck_true
  simp only [lowCheck, Bool.and_eq_true, beq_iff_eq] at h
  rw [fib1, map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  have := bv_xorRange (fun k => vec (k, 1)) 21
  rw [h.2, bv_zero] at this
  exact this.symm

/-- Every relation among the low jets is a multiple of `fib1`. -/
theorem low_eq (y : ℕ × ℕ →₀ ZMod 2) (hy : ↑y.support ⊆ LowSet)
    (hrel : Finsupp.linearCombination (ZMod 2) v y = 0) :
    y = ∑ d ∈ D0, y d • fib1 := by
  classical
  refine eq_sum_of_linearIndepOn_diff D0 (fun _ => fib1) lowIndep ?_ ?_ ?_ y hy hrel
  · intro d _; exact fib1_rel
  · intro d _ p hp
    have := Finsupp.mem_support_iff.mp hp
    rw [fib1_apply] at this
    split_ifs at this with h
    · exact ⟨h.2, by omega⟩
    · exact absurd rfl this
  · intro d hd d' hd'
    simp only [D0, Finset.mem_singleton] at hd hd'
    subst hd hd'
    simp [fib1_apply]

/-! ### The certificate of a configuration -/

/-- An entry: a designated high position `d`, a high bitmask `H` (positions `enc`), a low bitmask `L`. -/
abbrev Ent := (ℕ × ℕ) × ℕ × ℕ

/-- The high positions of `q` selected by `H`. -/
def hiL (q : List ℕ) (H : ℕ) : List (ℕ × ℕ) := (highList q).filter fun p => H.testBit (enc p)

/-- The checks of one entry. -/
def entOK (q : List ℕ) (Ds : List (ℕ × ℕ)) (e : Ent) : Bool :=
  (decide (e.1.1 < 21) && decide (2 ≤ e.1.2) && decide (e.1.2 < qv q e.1.1)) &&
    e.2.1.testBit (enc e.1) &&
      Ds.all (fun d' => d' == e.1 || !e.2.1.testBit (enc d')) &&
        (xorList ((hiL q e.2.1).map vec) ^^^
          xorRange (fun l => if e.2.2.testBit l then vec (l / 2, l % 2) else 0) 42) == 0 &&
          xorList ((hiL q e.2.1).map wP) == 0

/-- The low pattern (`2` bits) of a low bitmask at the cusp `k`. -/
def pat (L k : ℕ) : ℕ := (L >>> (2 * k)) % 4

/-- The high orders `2, …, q_k - 1` at `c_k` of a high bitmask, shifted to bits `0, 1, …`. -/
def hwin (q : List ℕ) (H k : ℕ) : ℕ := ((H >>> (16 * k)) % 2 ^ qv q k) >>> 2

/-- One more than the largest high order at `c_k` selected by `H` (`0` if none). -/
def hdeg (q : List ℕ) (H k : ℕ) : ℕ := if hwin q H k = 0 then 0 else Nat.log2 (hwin q H k) + 3

/-- The degree needed at the cusps of `q`. -/
def aPart (q : List ℕ) (H : ℕ) : ℕ :=
  ((List.range 21).map fun k => if qv q k = 0 then 0 else max 3 (hdeg q H k)).sum

/-- The number of cusps with `q = 0` whose low pattern differs from `s`. -/
def zc (q : List ℕ) (L s : ℕ) : ℕ :=
  ((List.range 21).filter fun k => qv q k == 0 && pat L k != s).length

/-- The minimum of `zc q L s` over `s < 4`. -/
def minZ (q : List ℕ) (L : ℕ) : ℕ := (List.range 4).foldl (fun acc s => min acc (zc q L s)) 21

/-- The count check for one combination. -/
def cntOK (q : List ℕ) (H L : ℕ) : Bool := decide (16 < aPart q H + minZ q L)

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

theorem enc_inj {p p' : ℕ × ℕ} (h : p.2 < 16) (h' : p'.2 < 16) (he : enc p = enc p') : p = p' := by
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
          xorRange (fun l => if e.2.2.testBit l then vec (l / 2, l % 2) else 0) 42 = 0 ∧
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
          xorRange (fun l => if (entOf ents d).2.testBit l then vec (l / 2, l % 2) else 0) 42 = 0 ∧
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

theorem minZ_le (q : List ℕ) (L s : ℕ) (hs : s < 4) : minZ q L ≤ zc q L s :=
  (foldl_min_le _ _ _).2 s (List.mem_range.mpr hs)

theorem testBit_pat (L k j : ℕ) (hj : j < 2) : (pat L k).testBit j = L.testBit (2 * k + j) := by
  rw [pat, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem pat_eq {L k k' : ℕ} (h : ∀ j < 2, L.testBit (2 * k + j) = L.testBit (2 * k' + j)) :
    pat L k = pat L k' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2
  · rw [testBit_pat _ _ _ hj, testBit_pat _ _ _ hj, h j hj]
  · rw [pat, pat, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow]
    simp [hj]

theorem pat_lt (L k : ℕ) : pat L k < 4 := Nat.mod_lt _ (by norm_num)

theorem testBit_hwin (q : List ℕ) (H k i : ℕ) :
    (hwin q H k).testBit i = (decide (2 + i < qv q k) && H.testBit (16 * k + (2 + i))) := by
  rw [hwin, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem b2z_one {a : Bool} : b2z a = 1 ↔ a = true := by cases a <;> decide

theorem b2z_zero {a : Bool} : b2z a = 0 ↔ a = false := by cases a <;> decide

/-! ### The main reduction -/

set_option maxHeartbeats 2000000 in
/-- **Soundness of the certificate of a configuration**: if `jobOK q ents cert`, then the jets are independent at
every `m` of degree `16` covered by `q`. -/
theorem indep_of_jobOK {q : List ℕ} {ents : List Ent} {cert : List (ℕ × ℕ)}
    (h : jobOK q ents cert = true) (m : ℕ → ℕ) (hsum : ∑ k ∈ Finset.range 21, m k = 16)
    (ha : ∀ k < 21, qv q k ≠ 0 → 3 ≤ m k) (hb : ∀ k < 21, 3 ≤ m k → m k ≤ qv q k) : Indep m := by
  classical
  obtain ⟨hnd, hent, hcert, hcount⟩ := ents_ok h
  rw [Indep, linearIndepOn_iff]
  intro x hx hrel
  rw [Finsupp.mem_supported] at hx
  have hxX : ∀ p, x p ≠ 0 → p.1 < 21 ∧ p.2 < m p.1 := fun p hp => hx (Finsupp.mem_support_iff.mpr hp)
  have hDmem : ∀ d ∈ (ents.map Prod.fst).toFinset, d ∈ ents.map Prod.fst :=
    fun d hd => List.mem_toFinset.mp hd
  -- a cusp with `m = 0` (degree `16 < 21`)
  obtain ⟨kz, hkz, hmkz⟩ : ∃ k < 21, m k = 0 := by
    by_contra hn
    push_neg at hn
    have : ∑ k ∈ Finset.range 21, 1 ≤ ∑ k ∈ Finset.range 21, m k :=
      Finset.sum_le_sum fun k hk => Nat.one_le_iff_ne_zero.mpr (hn k (Finset.mem_range.mp hk))
    simp at this; omega
  -- Step 1: the `P`-images
  have hP : Finsupp.linearCombination (ZMod 2) w x = 0 := by
    have := congrArg PLin hrel
    rw [Finsupp.apply_linearCombination, map_zero] at this
    have e : (PLin ∘ v) = w := by funext p; exact PLin_v p
    rwa [e] at this
  -- Step 2: the high part
  set xh := x.filter (fun p => 2 ≤ p.2) with hxh
  have hxh_supp : ↑xh.support ⊆ HighSet q := by
    intro p hp
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hp
    obtain ⟨hp1, hp3⟩ := hp
    obtain ⟨hk, hj⟩ := hx hp1
    exact ⟨hk, hp3, lt_of_lt_of_le hj (hb _ hk (by omega))⟩
  have hPh : Finsupp.linearCombination (ZMod 2) w xh = 0 := by
    have e := Finsupp.filter_add_filter_not x (fun p => 2 ≤ p.2)
    have hl : Finsupp.linearCombination (ZMod 2) w (x.filter fun p => ¬ 2 ≤ p.2) = 0 := by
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
    Finsupp.filter_apply_pos (fun p : ℕ × ℕ => 2 ≤ p.2) x (entry_of_mem h (hDmem d hd)).1.2.1
  have hkap_low : ∀ d p, p.2 < 2 → kap q ents d p = 0 := by
    intro d p hp
    by_contra hne
    have := kap_supp q ents d (Finsupp.mem_support_iff.mpr hne)
    exact absurd this.2.1 (by omega)
  have hxhigh : ∀ p, 2 ≤ p.2 → x p = ∑ d ∈ (ents.map Prod.fst).toFinset, x d * kap q ents d p := by
    intro p hp
    have e1 : x p = xh p := (Finsupp.filter_apply_pos (fun p : ℕ × ℕ => 2 ≤ p.2) x hp).symm
    rw [e1, hdel, Finset.sum_apply']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, hxhd d hd]
  -- Step 4: `y = x - ∑ x_d R_d`
  set y := x - ∑ d ∈ (ents.map Prod.fst).toFinset, x d • relD q ents d with hy
  have hyrel : Finsupp.linearCombination (ZMod 2) v y = 0 := by
    rw [hy, map_sub, hrel, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_zero (fun d hd => by rw [relD_rel h (hDmem d hd), smul_zero]), sub_zero]
  have hyv : ∀ p, y p = (if p.2 < 2 then x p else 0) -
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
  set c1 := y ((0 : ℕ), (1 : ℕ)) with hc1
  have hylow : ∀ k j, k < 21 → j < 2 → y (k, j) = if j = 1 then c1 else 0 := by
    intro k j hk hj
    have e := DFunLike.congr_fun hlow (k, j)
    rw [e, D0, Finset.sum_singleton, Finsupp.smul_apply, fib1_apply, smul_eq_mul]
    by_cases hj1 : j = 1
    · simp [hj1, hk, hc1]
    · simp [hj1]
  have hxlow : ∀ k j, k < 21 → j < 2 → x (k, j) = (if j = 1 then c1 else 0) +
      ∑ d ∈ (ents.map Prod.fst).toFinset, x d * b2z ((entOf ents d).2.testBit (2 * k + j)) := by
    intro k j hk hj
    have := hyv (k, j)
    rw [if_pos hj, hylow k j hk hj] at this
    simp only [lowF_apply, if_pos (And.intro hk hj)] at this
    rw [this]; ring
  -- the combination
  set cs := ents.map fun e => decide (x e.1 = 1) with hcs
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
  have hx0 : ∀ k j, k < 21 → m k = 0 → x (k, j) = 0 := by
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
    have hxL : ∀ k j, k < 21 → j < 2 → x (k, j) = (if j = 1 then c1 else 0) +
        b2z (Lc.testBit (2 * k + j)) := by
      intro k j hk hj
      rw [hxlow k j hk hj, hsel (fun e => e.2) (2 * k + j)]
    -- (i) the degree at the cusps of `q`
    have hA : aPart q Hc ≤ ∑ k ∈ Finset.range 21, if qv q k = 0 then 0 else m k := by
      rw [aPart, lsum_range]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      split_ifs with hq
      · exact le_refl 0
      · refine max_le (ha k hk hq) ?_
        unfold hdeg
        split_ifs with h0
        · exact Nat.zero_le _
        · have hlt : hwin q Hc k < 2 ^ (m k - 2) := by
            refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
            rw [testBit_hwin]
            by_contra hbit
            simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hbit
            have hp : (k, 2 + i) ∈ HighSet q := ⟨hk, by simp, hbit.1⟩
            have hxv := hxH _ hp
            rw [show enc (k, 2 + i) = 16 * k + (2 + i) by rfl, hbit.2] at hxv
            have hne : x (k, 2 + i) ≠ 0 := by rw [hxv]; decide
            have := (hxX _ hne).2
            simp only at this
            have := ha k hk hq
            omega
          have := (Nat.log2_lt h0).mpr hlt
          have := ha k hk hq
          omega
    -- (ii) the count at the cusps with `q = 0`
    have hbit : ∀ k k0, k < 21 → k0 < 21 → m k = 0 → m k0 = 0 → pat Lc k = pat Lc k0 := by
      intro k k0 hk hk0 hm hm0
      apply pat_eq
      intro j hj
      have e1 := hxL k j hk hj
      have e2 := hxL k0 j hk0 hj
      rw [hx0 _ _ hk hm] at e1
      rw [hx0 _ _ hk0 hm0] at e2
      exact bits_eq _ _ _ e1 e2
    have hZ : minZ q Lc ≤ ∑ k ∈ Finset.range 21, if qv q k = 0 then m k else 0 := by
      refine le_trans (minZ_le q Lc (pat Lc kz) (pat_lt _ _)) ?_
      rw [zc, filter_length_range]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hq : qv q k = 0
      · rw [if_pos hq]
        by_cases hm : m k = 0
        · have := hbit k kz hk hkz hm hmkz
          simp [hq, this]
        · split_ifs <;> omega
      · rw [if_neg hq]
        simp [hq]
    have hm2 : ∑ k ∈ Finset.range 21, m k = (∑ k ∈ Finset.range 21, if qv q k = 0 then 0 else m k) +
        ∑ k ∈ Finset.range 21, (if qv q k = 0 then m k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    omega
  · -- Case A: all `x_d = 0`, so `x` is a multiple of `fib1` vanishing at `kz`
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
    have hc0 : c1 = 0 := by
      have := hylow kz 1 hkz (by norm_num)
      rw [hyx, hx0 kz 1 hkz hmkz, if_pos rfl] at this
      exact this.symm
    rw [← hyx, hlow, D0, Finset.sum_singleton, ← hc1, hc0, zero_smul]

/-! ### The configurations (as codes in base `32`) -/

/-- The code of a list in base `32`. -/
def encode (l : List ℕ) : ℕ := l.foldr (fun x c => x + 32 * c) 0

/-- The configuration of a code (`21` digits in base `32`). -/
def decode (c : ℕ) : List ℕ := (List.range 21).map fun k => (c >>> (5 * k)) % 32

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

theorem decode_encode (l : List ℕ) (hl : l.length = 21) (h : ∀ x ∈ l, x < 32) :
    decode (encode l) = l := by
  apply List.ext_getElem (by simp [decode, hl])
  intro n h1 h2
  simp only [decode, List.getElem_map, List.getElem_range]
  rw [encode_digit l h n, List.getD_eq_getElem _ _ h2]

/-- The codes of the lists of length `n`, entries `0` or in `[3, cap]`, sum `b`. -/
def tailsC : ℕ → ℕ → ℕ → List ℕ
  | 0, b, _ => if b = 0 then [0] else []
  | n + 1, b, cap => (tailsC n b cap).map (fun c => 0 + 32 * c) ++
      (List.range' 3 (cap - 2)).flatMap fun a => if a ≤ b then (tailsC n (b - a) cap).map (fun c => a + 32 * c) else []

theorem mem_tailsC (cap : ℕ) : ∀ (l : List ℕ) (b : ℕ), (∀ x ∈ l, x = 0 ∨ (3 ≤ x ∧ x ≤ cap)) →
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
      refine ⟨x, ⟨x - 3, by omega, by omega⟩, ?_⟩
      have hxb : x ≤ b := by simp only [List.sum_cons] at hb; omega
      rw [if_pos hxb]
      exact List.mem_map.mpr ⟨encode t, ht, rfl⟩

/-- **The configurations** (codes): the zero configuration, and `a :: tl` with `a ∈ [3, 16]` (the value at
`c₀`, a maximal value) and `tl` of length `20`, entries `0` or in `[3, a]`, sum `16 - a`. -/
def confsC : List ℕ :=
  encode (List.replicate 21 0) :: (List.range' 3 14).flatMap fun a => (tailsC 20 (16 - a) a).map (fun c => a + 32 * c)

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

end Paper57.Stage3.Cert2.G43
