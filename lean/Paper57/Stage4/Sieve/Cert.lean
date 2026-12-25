import Paper57.Stage4.Sieve.MultKer
import Paper57.Stage3.Cert.GF2

/-!
# Paper 57, Stage 4, track S: kernel-checkable certificates for `lem:mult`

Generic (no level-specific content). The archive's sieve (`audit11/full_sieve.py`) certifies
that `B = U - V` is not principal on a curve `X/𝔽₂` by `lem:mult` with `𝓛 = 𝓜`
(`= 2K` for `p < 53`, `K` otherwise), in coordinates:

* a basis `s_0, …, s_{n-1}` of `H⁰(X, 𝓛) = L(A)` (quadratic monomials in a basis of weight-2 cusp
  forms mod 2, resp. the forms themselves) and linearly independent functions
  `p_0, …, p_{N-1}` with `s_i s_m = ∑_k T[i][m]_k p_k` (the multiplication table, bitmask `T[i][m]`;
  `SectionRing`);
* the evaluation rows `bp[i]`, `bm[i]` of `s_i` at the jets of `U` and of `V` (`SrcEval`);
* `F = ∑ f_m s_m`, `H_j = ∑ (h_j)_m s_m` (bitmasks `f`, `h_j` over `m < n`) with vanishing
  evaluation at `U`;
* the map `lam`: images of the unit vectors of `𝔽₂^N` under a linear map killing the
  coordinates of `F s_l` for all `l` (the archive's reduction modulo `F · H⁰(X, 𝓜)` followed by the
  projection to the free positions);
* the matrix `rows[i] = bm[i] ⊕ ⨁_j (lam(coordinates of s_i H_j) << (nw + j r))` and a rank
  certificate for it (`Paper57.Stage3.Cert.checkIndep`).

`SrcCert.check` checks all the finite conditions by `Nat` bit operations (kernel-evaluable).
`not_principal_of_check` is the soundness theorem: from `SectionRing`, `SrcEval` and a successful
check, `U - V` is not principal, through `not_principal_of_ker` (`lem:mult`). The certificate shows
that the map `G ↦ (G|_V, G H_j mod F · H⁰(X, 𝓜))` of `lem:mult` is injective; it uses about the
curve only the multiplication table and the two evaluation facts.
-/

namespace Paper57.Stage4.Sieve

open TauCeti Finset
open Paper57.Stage3.Cert (bv bv_xor bv_zero b2z bv_apply checkIndep linearIndependent_of_check)

/-! ### Bit operations -/

/-- `selFrom f m₀ R`: the `xor` of the `R[m]` with bit `m₀ + m` of `f` set. -/
def selFrom (f : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, r :: R => (if f.testBit m then r else 0) ^^^ selFrom f (m + 1) R

/-- `sel f R = ⨁_{m : bit m of f set} R[m]`. -/
def sel (f : ℕ) (R : List ℕ) : ℕ := selFrom f 0 R

lemma bv_ite (b : Bool) (r : ℕ) : bv (if b then r else 0) = b2z b • bv r := by
  cases b <;> simp [b2z, bv_zero]

lemma bv_selFrom (f : ℕ) : ∀ (R : List ℕ) (m₀ : ℕ),
    bv (selFrom f m₀ R) = ∑ m ∈ range R.length, b2z (f.testBit (m₀ + m)) • bv (R.getD m 0) := by
  intro R
  induction R with
  | nil => intro m₀; simp [selFrom, bv_zero]
  | cons r R ih =>
    intro m₀
    rw [selFrom, bv_xor, ih, bv_ite, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [show m₀ + 1 + m = m₀ + (m + 1) by omega]

lemma bv_sel (f : ℕ) (R : List ℕ) :
    bv (sel f R) = ∑ m ∈ range R.length, b2z (f.testBit m) • bv (R.getD m 0) := by
  rw [sel, bv_selFrom]
  simp

/-- The block of row `i` for the sections `hs`: `⨁_j lam(sel h_j row) << (off + j r)`. -/
def blk (lam : List ℕ) (r : ℕ) (row : List ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: hs, off => (sel (sel h row) lam <<< off) ^^^ blk lam r row hs (off + r)

/-- The certificate data of one source (all bitmasks). -/
structure SrcCert where
  /-- coordinates of `F` in the basis `s` -/
  f : ℕ
  /-- coordinates of the sections `H_j` in the basis `s` -/
  hs : List ℕ
  /-- evaluation rows of `s_i` at the jets of `U` (positive part) -/
  bp : List ℕ
  /-- evaluation rows of `s_i` at the jets of `V` (negative part) -/
  bm : List ℕ
  /-- the number of evaluation columns at `V` -/
  nw : ℕ
  /-- the number of columns per section `H_j` -/
  r : ℕ
  /-- the images of the unit vectors of `𝔽₂^N` under the map modulo `F · H⁰(X, 𝓜)` -/
  lam : List ℕ
  /-- the rows of the matrix of `lem:mult` -/
  rows : List ℕ
  /-- the rank certificate (`Paper57.Stage3.Cert.checkIndep`) -/
  cert : List (ℕ × ℕ)
  deriving Repr

/-- `rows[i] = bm[i] ⊕ blk(T[i])` for all `i`, with equal lengths. -/
def rowsOk (lam : List ℕ) (r : ℕ) (hs : List ℕ) (nw : ℕ) :
    List ℕ → List ℕ → List (List ℕ) → Bool
  | [], [], [] => true
  | x :: xs, b :: bs, t :: ts => x == (b ^^^ blk lam r t hs nw) && rowsOk lam r hs nw xs bs ts
  | _, _, _ => false

/-- The finite check of a source certificate against the multiplication table `T` (`n × n`
bitmasks over `N`). -/
def SrcCert.check (C : SrcCert) (n N : ℕ) (T : List (List ℕ)) : Bool :=
  T.length == n && T.all (fun row => row.length == n) && C.lam.length == N &&
    C.bp.length == n && C.bm.length == n && C.rows.length == n &&
    (List.range n).any (fun m => C.f.testBit m) &&
    sel C.f C.bp == 0 && C.hs.all (fun h => sel h C.bp == 0) &&
    T.all (fun row => sel (sel C.f row) C.lam == 0) &&
    rowsOk C.lam C.r C.hs C.nw C.rows C.bm T && checkIndep C.rows C.cert

/-! ### Linear algebra on bit vectors -/

/-- `v ↦ ∑_{k < N} v k • bv lam[k]`. -/
noncomputable def lamL (lam : List ℕ) (N : ℕ) : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
  ∑ k ∈ range N, (LinearMap.proj k : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2).smulRight (bv (lam.getD k 0))

lemma lamL_apply (lam : List ℕ) (N : ℕ) (v : ℕ → ZMod 2) :
    lamL lam N v = ∑ k ∈ range N, v k • bv (lam.getD k 0) := by
  simp [lamL, LinearMap.sum_apply]

lemma bv_sel_lam (w : ℕ) (lam : List ℕ) : bv (sel w lam) = lamL lam lam.length (bv w) := by
  rw [bv_sel, lamL_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [bv_apply]

lemma lamL_congr (lam : List ℕ) (N : ℕ) {a b : ℕ → ZMod 2} (h : ∀ k < N, a k = b k) :
    lamL lam N a = lamL lam N b := by
  rw [lamL_apply, lamL_apply]
  exact sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

/-- Shift of bit vectors by `o` (the vector of `x <<< o`). -/
noncomputable def shiftL (o : ℕ) : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
  LinearMap.pi fun t => if o ≤ t then LinearMap.proj (t - o) else 0

lemma bv_shiftLeft (x o : ℕ) : bv (x <<< o) = shiftL o (bv x) := by
  funext t
  by_cases h : o ≤ t
  · simp [shiftL, h, bv, Nat.testBit_shiftLeft]
  · simp [shiftL, h, bv, Nat.testBit_shiftLeft]

lemma blk_sum (lam : List ℕ) (r : ℕ) (T : List (List ℕ)) (n : ℕ) (c : ℕ → ZMod 2) :
    ∀ (hs : List ℕ) (off : ℕ),
      (∀ h ∈ hs, ∑ i ∈ range n, c i • bv (sel (sel h (T.getD i [])) lam) = 0) →
      ∑ i ∈ range n, c i • bv (blk lam r (T.getD i []) hs off) = 0 := by
  intro hs
  induction hs with
  | nil => intro off _; simp [blk, bv_zero]
  | cons h hs ih =>
    intro off hh
    simp only [blk, bv_xor, smul_add, sum_add_distrib, bv_shiftLeft]
    rw [ih (off + r) fun h' hh' => hh h' (List.mem_cons_of_mem _ hh'), add_zero]
    simp only [← map_smul, ← map_sum]
    rw [hh h List.mem_cons_self, map_zero]

lemma rowsOk_spec (lam : List ℕ) (r : ℕ) (hs : List ℕ) (nw : ℕ) :
    ∀ (xs bs : List ℕ) (ts : List (List ℕ)), rowsOk lam r hs nw xs bs ts = true →
      ∀ i < xs.length, xs.getD i 0 = bs.getD i 0 ^^^ blk lam r (ts.getD i []) hs nw := by
  intro xs
  induction xs with
  | nil => intro bs ts _ i hi; simp at hi
  | cons x xs ih =>
    intro bs ts h i hi
    match bs, ts, h with
    | b :: bs, t :: ts, h =>
      simp only [rowsOk, Bool.and_eq_true, beq_iff_eq] at h
      rcases i with _ | i
      · simpa using h.1
      · simpa using ih bs ts h.2 i (by simpa using hi)

/-! ### The section ring and the evaluation facts -/

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- `∑_{i < n} c i • s i`. -/
noncomputable def comb (n : ℕ) (s : ℕ → K) (c : ℕ → ZMod 2) : K := ∑ i ∈ range n, c i • s i

/-- (M) with (F) data. The section ring data for `𝓛 = 𝓜 ≅ 𝒪(A)` in the bases of the archive: `s_0, …, s_{n-1}` is
a basis of `L(A) = H⁰(X, 𝓛)`, `p_0, …, p_{N-1}` are linearly independent, and the multiplication
table is `s_i s_m = ∑_{k < N} T[i][m]_k p_k`. -/
structure SectionRing (A : Divisor (ZMod 2) K) (n N : ℕ) (T : List (List ℕ)) (s p : ℕ → K) :
    Prop where
  /-- (M) `s_i ∈ H⁰(X, 𝓛)` -/
  mem : ∀ i < n, s i ∈ riemannRochSpace A
  /-- (E)+(M) the `s_i` span `H⁰(X, 𝓛)` (with `mem`: a basis; dimension count by Riemann–Roch) -/
  span : ∀ g ∈ riemannRochSpace A, ∃ c : ℕ → ZMod 2, g = comb n s c
  /-- (M) `p_0, …, p_{N-1}` are linearly independent over `𝔽₂` -/
  indep : ∀ a : ℕ → ZMod 2, ∑ k ∈ range N, a k • p k = 0 → ∀ k < N, a k = 0
  /-- (M) the multiplication table (computed data) -/
  mul : ∀ i < n, ∀ m < n, s i * s m = ∑ k ∈ range N, bv ((T.getD i []).getD m 0) k • p k

/-- (M) with (F) data. The evaluation facts of one source: the rows `bp[i]` are the jets of `s_i` along `U` (a
section whose jets along `U` vanish lies in `L(A - U)`), and the rows `bm[i]` are the jets of
`s_i` along `V` (a section in `L(A - V)` has vanishing jets along `V`), in coordinates. -/
structure SrcEval (A : Divisor (ZMod 2) K) (n : ℕ) (s : ℕ → K) (U V : Divisor (ZMod 2) K)
    (C : SrcCert) : Prop where
  /-- (M) vanishing jets along `U` imply vanishing along `U` -/
  evalU : ∀ c : ℕ → ZMod 2, ∑ i ∈ range n, c i • bv (C.bp.getD i 0) = 0 →
    comb n s c ∈ riemannRochSpace (A - U)
  /-- (M) vanishing along `V` implies vanishing jets along `V` -/
  evalV : ∀ c : ℕ → ZMod 2, comb n s c ∈ riemannRochSpace (A - V) →
    ∑ i ∈ range n, c i • bv (C.bm.getD i 0) = 0

section Soundness

variable {A : Divisor (ZMod 2) K} {n N : ℕ} {T : List (List ℕ)} {s p : ℕ → K}

lemma comb_sel (R : SectionRing A n N T s p) (hT : ∀ row ∈ T, row.length = n) (hTn : T.length = n)
    (h : ℕ) {i : ℕ} (hi : i < n) :
    ∑ k ∈ range N, bv (sel h (T.getD i [])) k • p k = s i * comb n s (fun m => b2z (h.testBit m)) := by
  have hrow : (T.getD i []).length = n := by
    apply hT
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  rw [bv_sel, hrow, comb, mul_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_smul_comm, R.mul i hi m (mem_range.1 hm), smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_smul]

lemma rows_indep {rows : List ℕ} {cert : List (ℕ × ℕ)} (h : checkIndep rows cert = true)
    (hn : rows.length = n) (c : ℕ → ZMod 2)
    (hc : ∑ i ∈ range n, c i • bv (rows.getD i 0) = 0) : ∀ i < n, c i = 0 := by
  subst hn
  have hli := linearIndependent_of_check rows cert h
  rw [Fintype.linearIndependent_iff] at hli
  have hget : ∀ j : Fin rows.length, rows.get j = rows.getD j.val 0 := by
    intro j; simp [List.getD_eq_getElem?_getD]
  intro i hi
  have := hli (fun j => c j.val) (by
    simp only [hget]
    rw [Fin.sum_univ_eq_sum_range (fun j => c j • bv (rows.getD j 0)) rows.length]
    exact hc) ⟨i, hi⟩
  simpa using this

/-- The key step: a coefficient vector `c` of a section `G = ∑ c_i s_i` with `G ∈ L(A - V)` and
`G H_j ∈ F · L(A)` for all `j` is `0`. -/
lemma key (R : SectionRing A n N T s p) {U V : Divisor (ZMod 2) K} {C : SrcCert}
    (E : SrcEval A n s U V C) (hc : C.check n N T = true) (c : ℕ → ZMod 2)
    (hV : comb n s c ∈ riemannRochSpace (A - V))
    (hH : ∀ h ∈ C.hs, ∃ d : ℕ → ZMod 2,
      comb n s (fun m => b2z (C.f.testBit m)) * comb n s d =
        comb n s (fun m => b2z (h.testBit m)) * comb n s c) :
    ∀ i < n, c i = 0 := by
  simp only [SrcCert.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTn, hTl⟩, hlam⟩, hbp⟩, hbm⟩, hrows⟩, -⟩, -⟩, -⟩, hFlam⟩, hok⟩, hcert⟩ := hc
  have hTl' : ∀ row ∈ T, row.length = n := fun row h => by simpa using hTl row h
  apply rows_indep hcert hrows c
  have hspec := rowsOk_spec C.lam C.r C.hs C.nw C.rows C.bm T hok
  have hsplit : ∑ i ∈ range n, c i • bv (C.rows.getD i 0) =
      ∑ i ∈ range n, c i • bv (C.bm.getD i 0) +
        ∑ i ∈ range n, c i • bv (blk C.lam C.r (T.getD i []) C.hs C.nw) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hspec i (by rw [hrows]; exact mem_range.1 hi), bv_xor, smul_add]
  rw [hsplit, E.evalV c hV, zero_add]
  apply blk_sum
  intro h hh
  obtain ⟨d, hd⟩ := hH h hh
  -- coordinates of `G H` and of `F b`
  set wG : ℕ → ZMod 2 := ∑ i ∈ range n, c i • bv (sel h (T.getD i [])) with hwG
  set wF : ℕ → ZMod 2 := ∑ l ∈ range n, d l • bv (sel C.f (T.getD l [])) with hwF
  have hG : ∑ k ∈ range N, wG k • p k = comb n s c * comb n s (fun m => b2z (h.testBit m)) := by
    rw [comb, sum_mul]
    simp only [hwG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_mul_assoc, ← comb_sel R hTl' hTn h (mem_range.1 hi), smul_sum]
    exact sum_congr rfl fun k _ => by rw [smul_smul]
  have hF : ∑ k ∈ range N, wF k • p k = comb n s d * comb n s (fun m => b2z (C.f.testBit m)) := by
    rw [comb, sum_mul]
    simp only [hwF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_mul_assoc, ← comb_sel R hTl' hTn C.f (mem_range.1 hi), smul_sum]
    exact sum_congr rfl fun k _ => by rw [smul_smul]
  have hcoord : ∀ k < N, wG k = wF k := by
    have := R.indep (fun k => wG k - wF k) (by
      simp only [sub_smul, sum_sub_distrib, hG, hF]
      rw [mul_comm (comb n s d), hd, mul_comm, sub_self])
    intro k hk; exact sub_eq_zero.1 (this k hk)
  have hl : ∀ w, bv (sel w C.lam) = lamL C.lam N (bv w) := fun w => by rw [bv_sel_lam, hlam]
  simp only [hl, ← map_smul, ← map_sum]
  rw [← hwG, lamL_congr C.lam N hcoord, hwF, map_sum]
  refine sum_eq_zero fun l hl' => ?_
  rw [map_smul, ← hl]
  have := hFlam (T.getD l []) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hTn]; exact mem_range.1 hl')]
    exact List.getElem_mem _)
  rw [this, bv_zero, smul_zero]

/-- **Soundness.** From the section ring data, the evaluation facts of a source and a successful
check, `U - V` is not principal (`lem:mult` with `𝓛 = 𝓜 ≅ 𝒪(A)`, `F = ∑ f_m s_m`,
`H_j = ∑ (h_j)_m s_m`). -/
theorem not_principal_of_check (hK : IsFunctionField (ZMod 2) K) (R : SectionRing A n N T s p)
    {U V : Divisor (ZMod 2) K} (hV : 0 ≤ V) {C : SrcCert} (E : SrcEval A n s U V C)
    (hc : C.check n N T = true) : ¬ ∃ z : Kˣ, Divisor.principal hK z = U - V := by
  have hc' := hc
  simp only [SrcCert.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hbp⟩, -⟩, -⟩, ⟨m₀, hm₀, hfm⟩⟩, hfbp⟩, hhbp⟩, -⟩, -⟩, -⟩ := hc'
  set fz : ℕ → ZMod 2 := fun m => b2z (C.f.testBit m) with hfz
  have hU : ∀ w, sel w C.bp = 0 → comb n s (fun m => b2z (w.testBit m)) ∈ riemannRochSpace (A - U) := by
    intro w hw
    apply E.evalU
    have := congrArg bv hw
    rw [bv_sel, hbp, bv_zero] at this
    exact this
  have hF0 : comb n s fz ≠ 0 := by
    intro h0
    have := key R E hc fz (by rw [h0]; exact Submodule.zero_mem _)
      (fun h _ => ⟨0, by rw [h0, zero_mul, mul_zero]⟩) m₀ hm₀
    simp [hfz, hfm, b2z] at this
  refine not_principal_of_ker hK (ι := {h // h ∈ C.hs}) A A U V hV (comb n s fz) hF0
    (hU C.f hfbp) (fun h => comb n s (fun m => b2z (h.1.testBit m)))
    (fun h => hU h.1 (hhbp h.1 h.2)) ?_
  intro g hg hgV hgH
  obtain ⟨c, rfl⟩ := R.span g hg
  have hc0 := key R E hc c hgV (fun h hh => by
    obtain ⟨b, hb, hbe⟩ := hgH ⟨h, hh⟩
    obtain ⟨d, rfl⟩ := R.span b hb
    exact ⟨d, hbe⟩)
  rw [comb]
  exact sum_eq_zero fun i hi => by rw [hc0 i (mem_range.1 hi), zero_smul]

end Soundness

end Paper57.Stage4.Sieve
