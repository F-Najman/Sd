import Mathlib.Order.Basic
import Mathlib.Data.List.Basic

/-!
# Paper 57, Stage 2, track A: finite census and sieve-record data types

Data types for the generated census modules (`Census53`, ...): blocks of census sources (orbit
representatives) by degree, the single-point and pair records of the Hecke sieve with their
provenance (archive file and line), and the finite checks on them (contiguity of the record ranges).
-/

namespace Paper57.Stage2.Sieve

/-- A block of the census at a prime `p`: the sources (orbit representatives under `Δ(p)` of the
non-cuspidal closed points of `X₁(p)_{𝔽₂}`) `first, …, last` are those of degree `deg`; there are
`orbits = last - first + 1` of them, and their orbits contain `closedPoints` closed points. -/
structure CensusBlock where
  deg : ℕ
  first : ℕ
  last : ℕ
  orbits : ℕ
  closedPoints : ℕ
  deriving DecidableEq, Repr

/-- A single-point record of the sieve: the ordinary sources `first, …, last` passed the
non-principality test; `file`, `index`: where the archive records it (`index` is the 0-based index
in the `results` list of the JSON file); `matrices`: the number of non-principality matrices the
archive records for it. -/
structure SingleRec where
  first : ℕ
  last : ℕ
  file : String
  index : ℕ
  matrices : ℕ
  deriving Repr

/-- A pair record of the sieve: every pair task of total degree `total` passed the
non-principality test; provenance as for `SingleRec` (`index`: 0-based index in `results`). -/
structure PairRec where
  total : ℕ
  file : String
  index : ℕ
  matrices : ℕ
  deriving Repr

/-- The degree of source `i` according to the census blocks (`0` if `i` is in no block). -/
def srcDeg : List CensusBlock → ℕ → ℕ
  | [], _ => 0
  | b :: bs, i => if b.first ≤ i ∧ i ≤ b.last then b.deg else srcDeg bs i

/-- The blocks are consecutive from `a` and end at `n`, with degrees in `[lo, hi]`, and
`orbits = last - first + 1`. -/
def blocksChain (lo hi : ℕ) : ℕ → List CensusBlock → ℕ → Bool
  | a, [], n => a == n + 1
  | a, b :: bs, n => b.first == a && decide (a ≤ b.last) && decide (lo ≤ b.deg) &&
      decide (b.deg ≤ hi) && b.orbits == b.last + 1 - b.first && blocksChain lo hi (b.last + 1) bs n

/-- The record ranges are consecutive from `a` and end at `n`. -/
def recChain : ℕ → List SingleRec → ℕ → Bool
  | a, [], n => a == n + 1
  | a, r :: rs, n => r.first == a && decide (a ≤ r.last) && recChain (r.last + 1) rs n

lemma recChain_cover : ∀ (rs : List SingleRec) (a n : ℕ), recChain a rs n = true →
    ∀ i, a ≤ i → i ≤ n → ∃ r ∈ rs, r.first ≤ i ∧ i ≤ r.last := by
  intro rs
  induction rs with
  | nil =>
    intro a n h i h1 h2
    simp [recChain] at h
    omega
  | cons r rs ih =>
    intro a n h i h1 h2
    simp only [recChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hl⟩, hrest⟩ := h
    by_cases hi : i ≤ r.last
    · exact ⟨r, List.mem_cons_self .., by omega, hi⟩
    · obtain ⟨r', hr', h'⟩ := ih (r.last + 1) n hrest i (by omega) h2
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩

lemma blocksChain_deg : ∀ (bs : List CensusBlock) (lo hi a n : ℕ), blocksChain lo hi a bs n = true →
    ∀ i, a ≤ i → i ≤ n → lo ≤ srcDeg bs i ∧ srcDeg bs i ≤ hi := by
  intro bs
  induction bs with
  | nil =>
    intro lo hi a n h i h1 h2
    simp [blocksChain] at h
    omega
  | cons b bs ih =>
    intro lo hi a n h i h1 h2
    simp only [blocksChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hf, hl⟩, hlo⟩, hhi⟩, -⟩, hrest⟩ := h
    by_cases hi' : i ≤ b.last
    · simp only [srcDeg, show b.first ≤ i ∧ i ≤ b.last from ⟨by omega, hi'⟩, and_self, ite_true]
      exact ⟨hlo, hhi⟩
    · have hn : ¬ (b.first ≤ i ∧ i ≤ b.last) := fun h => hi' h.2
      simp only [srcDeg, hn, ite_false]
      exact ih lo hi (b.last + 1) n hrest i (by omega) h2

lemma blocksChain_mem : ∀ (bs : List CensusBlock) (lo hi a n : ℕ), blocksChain lo hi a bs n = true →
    ∀ i, a ≤ i → i ≤ n → srcDeg bs i ∈ bs.map (·.deg) := by
  intro bs
  induction bs with
  | nil =>
    intro lo hi a n h i h1 h2
    simp [blocksChain] at h
    omega
  | cons b bs ih =>
    intro lo hi a n h i h1 h2
    simp only [blocksChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hf, hl⟩, -⟩, -⟩, -⟩, hrest⟩ := h
    by_cases hi' : i ≤ b.last
    · simp only [srcDeg, show b.first ≤ i ∧ i ≤ b.last from ⟨by omega, hi'⟩, and_self, ite_true]
      exact List.mem_map_of_mem List.mem_cons_self
    · have hn : ¬ (b.first ≤ i ∧ i ≤ b.last) := fun h => hi' h.2
      simp only [srcDeg, hn, ite_false, List.map_cons]
      exact List.mem_cons_of_mem _ (ih lo hi (b.last + 1) n hrest i (by omega) h2)

/-- A type record: every reduction `Z` all of whose points are census points (`Δ(p)`-translates
of sources) and whose multiset of degrees is `degs` (all points ordinary) is excluded by the sieve;
`file`, `index`, `argument`: the ledger entry (`support_coverage.json`, 0-based index in `cases`). -/
structure TypeRec where
  degs : List ℕ
  file : String
  index : ℕ
  argument : String
  deriving Repr

/-- The shape of the element `α` of Table `alpha` used at a level: `1` (`p ∈ {41, 47, 59, 71}`),
`σ - 1` (non-strange `p`), `(σ - 1)(σ⁵ + 1)` (`p = 101`). -/
inductive AlphaShape
  | one
  | diaMinusOne
  | strange101
  deriving DecidableEq, Repr

/-- A level of Table 4 at which only ordinary closed points occur in degree `≤ dmax` (data). -/
structure OrdLevel where
  p : ℕ
  dmax : ℕ
  nSrc : ℕ
  blocks : List CensusBlock
  types : List TypeRec
  alpha : AlphaShape
  deriving Repr

/-- All non-decreasing lists with entries in `avail`, entries `≥ lo` and `> 0`, sum `≤ n`, and
length `≤ fuel`. -/
def sortedLists (avail : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, lo, n => [] :: (avail.filter (fun a => decide (lo ≤ a ∧ a ≤ n ∧ 0 < a))).flatMap
      (fun a => (sortedLists avail fuel a (n - a)).map (a :: ·))

lemma mem_sortedLists (avail : List ℕ) : ∀ (fuel lo n : ℕ) (l : List ℕ),
    l.Pairwise (· ≤ ·) → (∀ x ∈ l, x ∈ avail ∧ lo ≤ x ∧ 0 < x) → l.sum ≤ n → l.length ≤ fuel →
    l ∈ sortedLists avail fuel lo n := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n l _ _ _ hlen
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [sortedLists]
  | succ fuel ih =>
    intro lo n l hs hl hsum hlen
    cases l with
    | nil => simp [sortedLists]
    | cons a l =>
      simp only [sortedLists, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_map]
      right
      have ha := hl a List.mem_cons_self
      rw [List.sum_cons] at hsum
      rw [List.pairwise_cons] at hs
      refine ⟨a, ⟨ha.1, by simp; omega⟩, l, ?_, rfl⟩
      apply ih a (n - a) l hs.2
      · intro x hx
        exact ⟨(hl x (List.mem_cons_of_mem _ hx)).1, hs.1 x hx, (hl x (List.mem_cons_of_mem _ hx)).2.2⟩
      · omega
      · simp at hlen; omega

/-- The finite check of an ordinary-only level: the census blocks are consecutive from source `1`
to `nSrc` with degrees in `[1, dmax]`, and every non-empty multiset of census degrees of total
`≤ dmax` (as a non-decreasing list) has a type record. -/
def OrdLevel.check (L : OrdLevel) : Bool :=
  blocksChain 1 L.dmax 1 L.blocks L.nSrc &&
    (sortedLists (L.blocks.map (·.deg)) L.dmax 1 L.dmax).all
      (fun t => t.isEmpty || L.types.any (fun r => r.degs == t))

/-- A level of Table 4 whose Table 7 row allows all sums of supersingular points and non-rational
cusps (`73, 89, 109`): census blocks of all sources, the ordinary degrees `≤ dmax`, the least
degree `minNon` of a supersingular point or non-rational cusp, the records of the pure ordinary
types (`α = σ - 1`) and the records of the ordinary parts of the mixed types (`α = ⟨2⟩ - 1`). -/
structure MixLevel where
  p : ℕ
  dmax : ℕ
  nSrc : ℕ
  blocks : List CensusBlock
  ordDegs : List ℕ
  minNon : ℕ
  types : List TypeRec
  d2types : List TypeRec
  deriving Repr

/-- The finite check of a mixed level. -/
def MixLevel.check (L : MixLevel) : Bool :=
  blocksChain 1 L.dmax 1 L.blocks L.nSrc && decide (0 < L.minNon) && decide (L.minNon ≤ L.dmax) &&
    L.ordDegs.all (fun k => decide (0 < k)) &&
    (sortedLists L.ordDegs L.dmax 1 L.dmax).all
      (fun t => t.isEmpty || L.types.any (fun r => r.degs == t)) &&
    (sortedLists L.ordDegs (L.dmax - L.minNon) 1 (L.dmax - L.minNon)).all
      (fun t => t.isEmpty || L.d2types.any (fun r => r.degs == t))

end Paper57.Stage2.Sieve
