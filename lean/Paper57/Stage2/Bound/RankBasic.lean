import Mathlib

/-!
# Paper 57, Stage 2 (track C2): the matrices of `lem:intersection` and their rank modulo `2`

Derickx, Najman and Stoll, manuscript `Overleaf manuscript` at commit `c179ab2`,
`sections/04_global.tex`, Section 4.1: the definition of `ε_M` before `\label{lem:intersection}`,
the matrix of `lem:intersection`, and the rank computations in the proof of `\label{cor:bound}`.

* `eps M x` is `ε_M(x)`: `0` if the representative of `x` in `{0, …, M-1}` is `< M/2`, else `1`.
* `epsEntry M u n a = ε_M(n a) - ε_M(n u / a) ∈ ℤ`, for `a ∈ (ℤ/M)^×`.
* `EpsRankFull ℓ M m u`: the `m × (M-1)` matrix `(ε_M(na) - ε_M(nu/a))_{1 ≤ n ≤ m, a ∈ (ℤ/M)^×}` has
  rank `m` modulo `ℓ`, stated as linear independence of its `m` rows over `ZMod ℓ`.

Kernel-checkable certificates (`RankCert`, `checkCert`): for one `u`, a list of `m` triples
`(a_j, b_j, x_j)` where the `a_j ∈ {1, …, M-1}` are columns, `a_j b_j ≡ u (mod M)`, and the `x_j`
are the rows (as bitmasks) of a matrix `X` with `S X = 1` over `𝔽₂`, `S` the `m × m` submatrix of
the columns `a_j`. `checkCert` computes `S` from the definition of `ε_M` and checks `S X = 1` by
`xor` of bitmasks. `rank_of_check` is the soundness theorem.
-/

namespace Paper57.Stage2.Bound

/-- `ε_M(x)` (Section 4.1): `0` if the representative of `x` in `{0, …, M-1}` is less than `M/2`,
and `1` otherwise. (Only applied to units, whose representatives lie in `{1, …, M-1}`.) -/
def eps (M : ℕ) (x : ZMod M) : ℕ := if 2 * x.val < M then 0 else 1

/-- The entry `ε_M(n a) - ε_M(n u / a)` of the matrix of `lem:intersection`, in `ℤ`. -/
def epsEntry (M : ℕ) (u : ZMod M) (n : ℕ) (a : (ZMod M)ˣ) : ℤ :=
  (eps M ((n : ZMod M) * a) : ℤ) - (eps M ((n : ZMod M) * u * ((a⁻¹ : (ZMod M)ˣ) : ZMod M)) : ℤ)

/-- The `m × (M-1)` matrix `(ε_M(na) - ε_M(nu/a))_{1 ≤ n ≤ m, a ∈ (ℤ/M)^×}` has rank `m` modulo
`ℓ`: its rows (`n = 1, …, m`) are linearly independent over `ZMod ℓ`. -/
def EpsRankFull (ℓ M m : ℕ) (u : ZMod M) : Prop :=
  LinearIndependent (ZMod ℓ) fun n : Fin m => fun a : (ZMod M)ˣ =>
    ((epsEntry M u (n.val + 1) a : ℤ) : ZMod ℓ)

/-- The first `m'` rows of a matrix of rank `m` are independent (as in the proof of `cor:bound`). -/
theorem EpsRankFull.prefix {ℓ M m m' : ℕ} {u : ZMod M} (h : m' ≤ m) (H : EpsRankFull ℓ M m u) :
    EpsRankFull ℓ M m' u :=
  H.comp (Fin.castLE h) (Fin.castLE_injective h)

/-! ### Certificates -/

/-- `ε_M(x) = 1` for `x ∈ ℕ`, as a `Bool`. -/
def epsB (M x : ℕ) : Bool := decide (M ≤ 2 * (x % M))

/-- `Bool → ZMod 2`. -/
def b2z : Bool → ZMod 2
  | true => 1
  | false => 0

/-- The entry `S[n][j]` (mod 2) for the column triple `t = (a, b, x)`, `b = u / a`. -/
def sel (M n : ℕ) (t : ℕ × ℕ × ℕ) : Bool := epsB M (n * t.1) != epsB M (n * t.2.1)

/-- Row `n` of `S X` as a bitmask: the `xor` of the `x_j` with `S[n][j] = 1`. -/
def rowXor (M n : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: l => (if sel M n t then t.2.2 else 0) ^^^ rowXor M n l

/-- A rank certificate for one `u`. -/
structure RankCert where
  u : ℕ
  cols : List (ℕ × ℕ × ℕ)

/-- `1 ≤ a < M` and `a b ≡ u (mod M)`. -/
def colOK (M u : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  0 < t.1 && t.1 < M && (t.1 * t.2.1) % M == u % M

/-- The check of a certificate: `m` columns, all valid, and `S X = 1` row by row
(row `i` of `S X` is `2^i`, `i = 0, …, m-1`, row `i` of `S` being `n = i + 1`). -/
def checkCert (M m : ℕ) (c : RankCert) : Bool :=
  c.cols.length == m && c.cols.all (colOK M c.u) &&
    (List.range m).all fun i => rowXor M (i + 1) c.cols == 2 ^ i

/-! ### Soundness -/

theorem b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

theorem testBit_rowXor (M n k : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    b2z ((rowXor M n l).testBit k) = ∑ j ∈ Finset.range l.length,
      b2z (sel M n (l.getD j (0, 0, 0))) * b2z ((l.getD j (0, 0, 0)).2.2.testBit k) := by
  induction l with
  | nil => simp [rowXor, b2z]
  | cons t l ih =>
    rw [List.length_cons, Finset.sum_range_succ', rowXor, Nat.testBit_xor, b2z_xor, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
    congr 1
    cases sel M n t <;> simp [b2z]

/-- The entry of `lem:intersection` at a valid column, modulo `2`. -/
theorem epsEntry_cast {M u : ℕ} (n : ℕ) (t : ℕ × ℕ × ℕ) (ht : colOK M u t = true)
    (hcop : Nat.Coprime t.1 M) :
    ((epsEntry M (u : ZMod M) n (ZMod.unitOfCoprime t.1 hcop) : ℤ) : ZMod 2) = b2z (sel M n t) := by
  obtain ⟨a, b, x⟩ := t
  simp only [colOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨-, -⟩, hab⟩ := ht
  have hU : ((ZMod.unitOfCoprime a hcop : (ZMod M)ˣ) : ZMod M) = (a : ZMod M) := rfl
  have hab' : ((a : ZMod M) * (b : ZMod M)) = (u : ZMod M) := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod (a * b), hab, ZMod.natCast_mod]
  have hinv : (u : ZMod M) * (((ZMod.unitOfCoprime a hcop)⁻¹ : (ZMod M)ˣ) : ZMod M) = b := by
    rw [← hab', mul_comm (a : ZMod M), mul_assoc, ← hU, Units.mul_inv, mul_one]
  have e1 : eps M ((n : ZMod M) * ((ZMod.unitOfCoprime a hcop : (ZMod M)ˣ) : ZMod M)) =
      if 2 * ((n * a) % M) < M then 0 else 1 := by
    rw [hU, ← Nat.cast_mul, eps, ZMod.val_natCast]
  have e2 : eps M ((n : ZMod M) * (u : ZMod M) *
      (((ZMod.unitOfCoprime a hcop)⁻¹ : (ZMod M)ˣ) : ZMod M)) =
      if 2 * ((n * b) % M) < M then 0 else 1 := by
    rw [mul_assoc, hinv, ← Nat.cast_mul, eps, ZMod.val_natCast]
  simp only [epsEntry, e1, e2, sel, epsB]
  by_cases h1 : 2 * (n * a % M) < M <;> by_cases h2 : 2 * (n * b % M) < M <;>
    simp [h1, h2, b2z, not_le.mpr, le_of_not_gt]

/-- Soundness of `checkCert`: the matrix of `lem:intersection` for `u` has rank `m` modulo `2`. -/
theorem rank_of_check {M m : ℕ} (hM : M.Prime) (c : RankCert) (h : checkCert M m c = true) :
    EpsRankFull 2 M m (c.u : ZMod M) := by
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hlen, hcols⟩, hrows⟩ := h
  set T : ℕ → ℕ × ℕ × ℕ := fun j => c.cols.getD j (0, 0, 0) with hT
  have hTmem : ∀ j < m, T j ∈ c.cols := by
    intro j hj
    simp only [hT, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have hok : ∀ j < m, colOK M c.u (T j) = true := fun j hj => hcols _ (hTmem j hj)
  have hcop : ∀ j < m, Nat.Coprime (T j).1 M := by
    intro j hj
    have := hok j hj
    simp only [colOK, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h0, hlt⟩, -⟩ := this
    exact Nat.Coprime.symm (hM.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h0 hlt))
  -- the bit lemma: `S X = 1`
  have hSX : ∀ i < m, ∀ k, (if i = k then (1 : ZMod 2) else 0) = ∑ j ∈ Finset.range m,
      b2z (sel M (i + 1) (T j)) * b2z ((T j).2.2.testBit k) := by
    intro i hi k
    have := testBit_rowXor M (i + 1) k c.cols
    rw [hrows i hi, Nat.testBit_two_pow, hlen] at this
    rw [← this]
    by_cases hik : i = k <;> simp [hik, b2z]
  rw [EpsRankFull, Fintype.linearIndependent_iff]
  intro g hg i₀
  -- evaluate the relation at the columns
  have hcol : ∀ j < m, ∑ i : Fin m, g i * b2z (sel M (i.val + 1) (T j)) = 0 := by
    intro j hj
    have := congrFun hg (ZMod.unitOfCoprime (T j).1 (hcop j hj))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [epsEntry_cast (i.val + 1) (T j) (hok j hj) (hcop j hj)]
  calc g i₀ = ∑ i : Fin m, g i * (if (i : ℕ) = (i₀ : ℕ) then 1 else 0) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb
          simp [Fin.val_ne_of_ne hb]
        · simp
    _ = ∑ i : Fin m, g i * ∑ j ∈ Finset.range m,
          b2z (sel M (i.val + 1) (T j)) * b2z ((T j).2.2.testBit i₀) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hSX i i.isLt i₀]
    _ = ∑ j ∈ Finset.range m, (∑ i : Fin m, g i * b2z (sel M (i.val + 1) (T j))) *
          b2z ((T j).2.2.testBit i₀) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hcol j (Finset.mem_range.mp hj), zero_mul]

/-- From a complete list of certificates: for every `u ∈ (ℤ/M)^×` the matrix has rank `m`
modulo `2`. -/
theorem rank_all {M m : ℕ} (hM : M.Prime) (certs : List RankCert)
    (hc : certs.all (checkCert M m) = true) (hu : certs.map RankCert.u = List.range' 1 (M - 1)) :
    ∀ u : (ZMod M)ˣ, EpsRankFull 2 M m (u : ZMod M) := by
  intro u
  have : NeZero M := ⟨hM.ne_zero⟩
  have : Fact M.Prime := ⟨hM⟩
  have hlt : (u : ZMod M).val < M := ZMod.val_lt _
  have hne : (u : ZMod M).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero]
    exact u.ne_zero
  have hmem : (u : ZMod M).val ∈ certs.map RankCert.u := by
    rw [hu, List.mem_range']
    exact ⟨(u : ZMod M).val - 1, by omega, by omega⟩
  obtain ⟨c, hc', hcu⟩ := List.mem_map.mp hmem
  rw [List.all_eq_true] at hc
  have := rank_of_check hM c (hc c hc')
  rwa [hcu, ZMod.natCast_zmod_val] at this

end Paper57.Stage2.Bound
