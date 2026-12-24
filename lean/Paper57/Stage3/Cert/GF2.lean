import Mathlib

/-!
# Paper 57, Stage 3, track C: linear algebra over `𝔽₂` with bitmask vectors

Generic infrastructure for the kernel certificates of track C (no paper content).

* `bv v : ℕ → ZMod 2` is the vector of `𝔽₂^(ℕ)` whose coordinates are the bits of `v`.
* `checkIndep vs cert` checks a certificate that the vectors `bv v`, `v ∈ vs`, are linearly
  independent over `ZMod 2`: `cert` is a list of `n = vs.length` pairs `(c_j, x_j)`, where the `c_j`
  are coordinates (rows) and the `x_j` (bitmasks over `i < n`) are the rows of a matrix `X` with
  `S X = 1`, `S` the `n × n` matrix `S i j = bit c_j of vs[i]`. Row `i` of `S X` is the `xor` of the
  `x_j` with `S i j = 1`; it must be `2 ^ i`. This is the format of track C2
  (`Paper57.Stage2.Bound.checkCert`), with `S` read off the bitmasks.
* `linearIndependent_of_check` is the soundness theorem; `linearIndepOn_of_check` restates it for
  the set of positions of a list, for a vector-valued function of positions.
* `xorList`, `bv_xorList`: the `xor` of a list of bitmasks is the sum of their vectors (used to
  check relations `∑ v = 0` in the kernel).
* `eq_sum_of_linearIndepOn_diff`: the deletion lemma. If the vectors on `S \ D` are independent and
  each `d ∈ D` has a relation `ρ d` supported on `S` with `ρ d d' = δ_{d d'}` on `D`, then every
  relation supported on `S` is `∑_{d ∈ D} c d • ρ d`.
-/

namespace Paper57.Stage3.Cert

/-- The vector of `𝔽₂^(ℕ)` with coordinates the bits of `v`. -/
def bv (v : ℕ) : ℕ → ZMod 2 := fun i => if v.testBit i then 1 else 0

theorem bv_xor (a b : ℕ) : bv (a ^^^ b) = bv a + bv b := by
  funext i
  simp only [bv, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem bv_zero : bv 0 = 0 := by
  funext i; simp [bv]

/-- `xor` of `f 0, …, f (n-1)`. -/
def xorRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => xorRange f n ^^^ f n

theorem bv_xorRange (f : ℕ → ℕ) (n : ℕ) :
    bv (xorRange f n) = ∑ s ∈ Finset.range n, bv (f s) := by
  induction n with
  | zero => simp [xorRange, bv_zero]
  | succ n ih => rw [xorRange, bv_xor, ih, Finset.sum_range_succ]

/-- `xor` of a list of bitmasks. -/
def xorList : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ xorList l

theorem bv_xorList (l : List ℕ) : bv (xorList l) = (l.map bv).sum := by
  induction l with
  | nil => simp [xorList, bv_zero]
  | cons a l ih => simp [xorList, bv_xor, ih]

/-! ### Independence certificates -/

/-- Row `v` of `S X`: the `xor` of the `x_j` for the pairs `(c_j, x_j)` with bit `c_j` of `v` set. -/
def rowXor (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t :: l => (if v.testBit t.1 then t.2 else 0) ^^^ rowXor v l

/-- Row `i` of `S X` is `2 ^ i` for the rows `vs` starting at index `i`. -/
def checkRows (cert : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, v :: vs => rowXor v cert == 2 ^ i && checkRows cert (i + 1) vs

/-- The certificate check: `n` pairs and `S X = 1`. -/
def checkIndep (vs : List ℕ) (cert : List (ℕ × ℕ)) : Bool :=
  cert.length == vs.length && checkRows cert 0 vs

/-- `Bool → ZMod 2`. -/
def b2z : Bool → ZMod 2
  | true => 1
  | false => 0

theorem b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem bv_apply (v i : ℕ) : bv v i = b2z (v.testBit i) := by
  unfold bv b2z; cases v.testBit i <;> rfl

theorem testBit_rowXor (v k : ℕ) (l : List (ℕ × ℕ)) :
    b2z ((rowXor v l).testBit k) = ∑ j ∈ Finset.range l.length,
      b2z (v.testBit (l.getD j (0, 0)).1) * b2z ((l.getD j (0, 0)).2.testBit k) := by
  induction l with
  | nil => simp [rowXor, b2z]
  | cons t l ih =>
    rw [List.length_cons, Finset.sum_range_succ', rowXor, Nat.testBit_xor, b2z_xor, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
    congr 1
    cases v.testBit t.1 <;> simp [b2z]

theorem checkRows_spec (cert : List (ℕ × ℕ)) :
    ∀ (vs : List ℕ) (i₀ : ℕ), checkRows cert i₀ vs = true →
      ∀ i < vs.length, rowXor (vs.getD i 0) cert = 2 ^ (i₀ + i) := by
  intro vs
  induction vs with
  | nil => intro i₀ _ i hi; simp at hi
  | cons v vs ih =>
    intro i₀ h i hi
    simp only [checkRows, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (i₀ + 1) h.2 i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rw [this]; congr 1; omega

/-- **Soundness** of `checkIndep`: the vectors `bv v`, `v ∈ vs`, are linearly independent. -/
theorem linearIndependent_of_check (vs : List ℕ) (cert : List (ℕ × ℕ))
    (h : checkIndep vs cert = true) :
    LinearIndependent (ZMod 2) (fun i : Fin vs.length => bv (vs.get i)) := by
  simp only [checkIndep, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hrows⟩ := h
  have hrow := checkRows_spec cert vs 0 hrows
  set m := vs.length with hm
  set T : ℕ → ℕ × ℕ := fun j => cert.getD j (0, 0) with hT
  have hSX : ∀ i < m, ∀ k, (if i = k then (1 : ZMod 2) else 0) = ∑ j ∈ Finset.range m,
      b2z ((vs.getD i 0).testBit (T j).1) * b2z ((T j).2.testBit k) := by
    intro i hi k
    have := testBit_rowXor (vs.getD i 0) k cert
    rw [hrow i hi, zero_add, Nat.testBit_two_pow, hlen] at this
    rw [← this]
    by_cases hik : i = k <;> simp [hik, b2z]
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  have hget : ∀ i : Fin m, vs.get i = vs.getD i.val 0 := by
    intro i
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  have hcol : ∀ j, ∑ i : Fin m, g i * b2z ((vs.getD i.val 0).testBit (T j).1) = 0 := by
    intro j
    have := congrFun hg (T j).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hget i, bv_apply]
  calc g i₀ = ∑ i : Fin m, g i * (if (i : ℕ) = (i₀ : ℕ) then 1 else 0) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb
          simp [Fin.val_ne_of_ne hb]
        · simp
    _ = ∑ i : Fin m, g i * ∑ j ∈ Finset.range m,
          b2z ((vs.getD i.val 0).testBit (T j).1) * b2z ((T j).2.testBit i₀) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hSX i i.isLt i₀]
    _ = ∑ j ∈ Finset.range m, (∑ i : Fin m, g i * b2z ((vs.getD i.val 0).testBit (T j).1)) *
          b2z ((T j).2.testBit i₀) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hcol j, zero_mul]

/-- **Soundness**, for positions: if the certificate checks for the vectors of the positions in the
list `L`, the vectors `bv (vec q)` are linearly independent on the set of positions of `L`. -/
theorem linearIndepOn_of_check {ι : Type*} (vec : ι → ℕ) (L : List ι) (cert : List (ℕ × ℕ))
    (h : checkIndep (L.map vec) cert = true) :
    LinearIndepOn (ZMod 2) (fun q => bv (vec q)) {q | q ∈ L} := by
  have h1 := linearIndependent_of_check _ cert h
  have h2 : LinearIndependent (ZMod 2) ((fun q => bv (vec q)) ∘ fun i : Fin L.length => L.get i) := by
    have e : (L.map vec).length = L.length := List.length_map _
    convert h1.comp (Fin.cast e.symm) (Fin.cast_injective _) using 1
    funext i
    simp [Function.comp]
  have hinj : Function.Injective fun i : Fin L.length => L.get i := by
    have := h2.injective
    exact fun a b hab => this (by simp only [Function.comp] at hab ⊢; rw [hab])
  have hr : {q | q ∈ L} = Set.range fun i : Fin L.length => L.get i := by
    ext q; simp [List.mem_iff_get]
  rw [hr, linearIndepOn_range_iff hinj]
  exact h2

/-! ### The deletion lemma -/

/-- **Deletion lemma.** Let `S` be a set of positions and `D ⊆ S` a finite set of "designated"
positions, each with a relation `ρ d` (`∑ (ρ d) q • v q = 0`) supported on `S`, such that
`ρ d d' = δ_{d d'}` for `d, d' ∈ D`. If the vectors on `S \ D` are independent, every relation `c`
supported on `S` is `∑_{d ∈ D} c d • ρ d`. -/
theorem eq_sum_of_linearIndepOn_diff {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module (ZMod 2) M]
    {v : ι → M} {S : Set ι} (D : Finset ι) (ρ : ι → ι →₀ ZMod 2)
    (hind : LinearIndepOn (ZMod 2) v (S \ ↑D))
    (hρrel : ∀ d ∈ D, Finsupp.linearCombination (ZMod 2) v (ρ d) = 0)
    (hρsupp : ∀ d ∈ D, ↑(ρ d).support ⊆ S)
    (hρD : ∀ d ∈ D, ∀ d' ∈ D, ρ d d' = if d = d' then 1 else 0)
    (c : ι →₀ ZMod 2) (hc : ↑c.support ⊆ S) (hrel : Finsupp.linearCombination (ZMod 2) v c = 0) :
    c = ∑ d ∈ D, c d • ρ d := by
  set c' := c - ∑ d ∈ D, c d • ρ d with hc'
  have hrel' : Finsupp.linearCombination (ZMod 2) v c' = 0 := by
    rw [hc', map_sub, hrel, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_zero (fun d hd => by rw [hρrel d hd, smul_zero]), sub_zero]
  have hval : ∀ q, c' q = c q - ∑ d ∈ D, c d * ρ d q := by
    intro q
    simp [hc', Finsupp.sub_apply, Finset.sum_apply']
  have hsupp : c' ∈ Finsupp.supported (ZMod 2) (ZMod 2) (S \ ↑D) := by
    intro q hq
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hq
    refine ⟨?_, ?_⟩
    · by_contra hqS
      apply hq
      rw [hval]
      have h1 : c q = 0 := by
        by_contra h; exact hqS (hc (by simpa using h))
      have h2 : ∀ d ∈ D, ρ d q = 0 := by
        intro d hd
        by_contra h; exact hqS (hρsupp d hd (by simpa using h))
      rw [h1, Finset.sum_eq_zero (fun d hd => by rw [h2 d hd, mul_zero]), sub_zero]
    · intro hqD
      apply hq
      rw [hval, Finset.sum_eq_single q]
      · simp [hρD q hqD q hqD]
      · intro d hd hdq
        simp [hρD d hd q hqD, hdq]
      · intro h; exact absurd hqD h
  have := (linearIndepOn_iff.mp hind) c' hsupp hrel'
  rw [hc', sub_eq_zero] at this
  exact this

end Paper57.Stage3.Cert
