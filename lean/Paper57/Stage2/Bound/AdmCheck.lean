import Paper57.Stage2.Bound.AdmTrees
import Paper57.Large

/-!
# Paper 57, Stage 2 (track C2): the checks of the enumeration of the `2`-admissible primes

Proof of `\label{cor:bound}` (`sections/04_global.tex`, `Overleaf manuscript` c179ab2), last paragraph:
"we compute the admissible primes above `10^5`" (archive `degree22/verify_prime_coverage.py`).

For a degree `d0 ∈ [11, 22]`, `Concl d0 p` is the conclusion of `cor:bound` for `p`:
`p ≤ B(d0)`, and `p ∈ largePrimes d0` if `p > 10^5`. A factor `k` is *good* for `d0`
(`goodK`) if `0 < k ≤ min(B(d0), 10^5)` or `k` is found in the tree of `largePrimes d0`; then
every prime divisor of `k` satisfies `Concl d0` (`goodK_sound`; the listed primes have no divisor
in `[2, 20]` and are `≤ B(d0) < 21 · 10^5`, so a prime divisor `> 10^5` of a listed `k` is `k`).
A factor list for `N` is valid (`factorsOK`) if it is empty and `N` is good, or its product is `N`
and all its members are good.

For the curves: `entryOK f t fs` says that if `t` is odd or a supersingular trace, then `fs` is a
valid factor list of `N = 2^f + 1 - t` for `d0 = max(f, 11)`; `Covered f a b` says that every
`t ∈ [a, b)` has a valid entry. The certificates are in `AdmF*.lean` (`AdmCover.covered_all`).
-/

namespace Paper57.Stage2.Bound

open Paper57 Paper57.Large

/-- `min(B(d0), 10^5)`. -/
def smallB (d0 : ℕ) : ℕ := min (boundB d0) (10 ^ 5)

/-- `k` is good for `d0`: small, or one of the listed primes. -/
def goodK (d0 k : ℕ) : Bool :=
  (decide (0 < k) && decide (k ≤ smallB d0)) || BT.find k (treeOf d0)

/-- `d0 = max(f, 11)`. -/
def dOf (f : ℕ) : ℕ := max f 11

/-- `t` is odd or a supersingular trace over `𝔽_{2^f}`. -/
def condT (f : ℕ) (t : ℤ) : Bool := t % 2 != 0 || (ssTraces f).contains t

/-- `N = 2^f + 1 - t` (as a natural number; nonnegative in the range used). -/
def nOf (f : ℕ) (t : ℤ) : ℕ := (2 ^ f + 1 - t).toNat

/-- A valid factor list for `N` and `d0`. -/
def factorsOK (d0 N : ℕ) (fs : List ℕ) : Bool :=
  if fs.isEmpty then goodK d0 N else fs.prod == N && fs.all (goodK d0)

/-- The entry for `(f, t)`. -/
def entryOK (f : ℕ) (t : ℤ) (fs : List ℕ) : Bool := !condT f t || factorsOK (dOf f) (nOf f t) fs

/-- The entries for `t, t+1, …`. -/
def rangeOK (f : ℕ) : ℤ → List (List ℕ) → Bool
  | _, [] => true
  | t, fs :: L => entryOK f t fs && rangeOK f (t + 1) L

/-- Every `t ∈ [a, b)` has a valid entry. -/
def Covered (f : ℕ) (a b : ℤ) : Prop := ∀ t, a ≤ t → t < b → ∃ fs, entryOK f t fs = true

theorem Covered.trans {f : ℕ} {a b c : ℤ} (h1 : Covered f a b) (h2 : Covered f b c) :
    Covered f a c := by
  intro t ha hc
  rcases lt_or_ge t b with h | h
  · exact h1 t ha h
  · exact h2 t h hc

theorem covered_of_rangeOK {f : ℕ} {a b : ℤ} {L : List (List ℕ)} (h : rangeOK f a L = true)
    (hb : a + L.length = b) : Covered f a b := by
  induction L generalizing a with
  | nil => intro t ha hb'; simp at hb; omega
  | cons fs L ih =>
    simp only [rangeOK, Bool.and_eq_true] at h
    intro t ha htb
    rcases eq_or_lt_of_le ha with h' | h'
    · exact ⟨fs, h' ▸ h.1⟩
    · refine ih h.2 ?_ t (by omega) htb
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hb
      omega

/-- The toric entry `(f, factors of 2^f - 1, factors of 2^f + 1)`, `d0 = max(f + 1, 11)`. -/
def toricOK (c : ℕ × List ℕ × List ℕ) : Bool :=
  factorsOK (max (c.1 + 1) 11) (2 ^ c.1 - 1) c.2.1 && factorsOK (max (c.1 + 1) 11) (2 ^ c.1 + 1) c.2.2

/-! ### Soundness -/

/-- The conclusion of `cor:bound` for `p` and `d0`. -/
def Concl (d0 p : ℕ) : Prop := p ≤ boundB d0 ∧ (10 ^ 5 < p → p ∈ largePrimes d0)

/-- The listed primes lie in `(10^5, B(d)]` and have no divisor in `[2, 20]`. -/
theorem largePrimes_facts : ∀ d ∈ List.range' 18 5, (largePrimes d).all (fun k =>
    decide (10 ^ 5 < k) && decide (k ≤ boundB d) &&
      (List.range' 2 19).all fun j => k % j != 0) = true := by
  decide +kernel

/-- The lists are increasing in `d`. -/
theorem largePrimes_step : ∀ d ∈ List.range' 18 4,
    (largePrimes d).all (fun x => BT.find x (treeOf (d + 1))) = true := by
  decide +kernel

theorem boundB_mono : ∀ d0 ∈ List.range' 11 12, ∀ d ∈ List.range' 11 12, d0 ≤ d →
    boundB d0 ≤ boundB d := by
  decide +kernel

theorem boundB_le (d : ℕ) (h11 : 11 ≤ d) (h22 : d ≤ 22) : boundB d ≤ 2099200 := by
  interval_cases d <;> simp [boundB]

theorem largePrimes_nil (d : ℕ) (h : d ≤ 17) : largePrimes d = [] := by
  interval_cases d <;> rfl

theorem largePrimes_succ {d x : ℕ} (h : d ≤ 21) (hx : x ∈ largePrimes d) :
    x ∈ largePrimes (d + 1) := by
  rcases (show d ≤ 17 ∨ 18 ≤ d by omega) with hd | hd
  · rw [largePrimes_nil d hd] at hx; simp at hx
  · have hr : d ∈ List.range' 18 4 := by simp only [List.mem_range'_1]; omega
    have hr' : d + 1 ∈ List.range' 18 5 := by simp only [List.mem_range'_1]; omega
    have := largePrimes_step d hr
    rw [List.all_eq_true] at this
    have := BT.find_sound (this x hx)
    rwa [treeOf_toList (d + 1) hr'] at this

theorem largePrimes_mono {d0 d x : ℕ} (h : d0 ≤ d) (h22 : d ≤ 22) (hx : x ∈ largePrimes d0) :
    x ∈ largePrimes d := by
  induction d, h using Nat.le_induction with
  | base => exact hx
  | succ n hn ih => exact largePrimes_succ (by omega) (ih (by omega))

theorem Concl.mono {d0 d p : ℕ} (h11 : 11 ≤ d0) (h : d0 ≤ d) (h22 : d ≤ 22) (H : Concl d0 p) :
    Concl d p := by
  refine ⟨H.1.trans (boundB_mono d0 ?_ d ?_ h), fun hp => largePrimes_mono h h22 (H.2 hp)⟩
  · simp only [List.mem_range'_1]; omega
  · simp only [List.mem_range'_1]; omega

theorem goodK_sound {d0 k p : ℕ} (h11 : 11 ≤ d0) (h22 : d0 ≤ 22) (hk : goodK d0 k = true)
    (_hp : p.Prime) (hpk : p ∣ k) : Concl d0 p := by
  simp only [goodK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨hk0, hks⟩ | hk
  · have := Nat.le_of_dvd hk0 hpk
    simp only [smallB, le_min_iff] at hks
    exact ⟨by omega, fun h => by omega⟩
  · have hmem := BT.find_sound hk
    rcases (show d0 ≤ 17 ∨ 18 ≤ d0 by omega) with hd | hd
    · interval_cases d0 <;> simp [treeOf, BT.toList] at hmem
    · have hr : d0 ∈ List.range' 18 5 := by simp only [List.mem_range'_1]; omega
      rw [treeOf_toList d0 hr] at hmem
      have hf := largePrimes_facts d0 hr
      rw [List.all_eq_true] at hf
      have hk' := hf k hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
        bne_iff_ne, ne_eq] at hk'
      obtain ⟨⟨hlo, hhi⟩, hj⟩ := hk'
      have hpk' := Nat.le_of_dvd (by omega) hpk
      refine ⟨by omega, fun hp5 => ?_⟩
      obtain ⟨j, hj'⟩ := hpk
      have hB := boundB_le d0 h11 h22
      have hj1 : j = 1 := by
        by_contra hne
        have hj0 : j ≠ 0 := by rintro rfl; simp at hj'; omega
        have hj20 : j ≤ 20 := by
          by_contra h20
          have : p * 21 ≤ p * j := Nat.mul_le_mul_left p (by omega)
          omega
        exact hj j ⟨by omega, by omega⟩ (by rw [hj']; exact Nat.mul_mod_left p j)
      rw [hj', hj1, mul_one] at hmem
      exact hmem

theorem factorsOK_sound {d0 N p : ℕ} {fs : List ℕ} (h11 : 11 ≤ d0) (h22 : d0 ≤ 22)
    (hN : factorsOK d0 N fs = true) (hp : p.Prime) (hpN : p ∣ N) : Concl d0 p := by
  unfold factorsOK at hN
  split_ifs at hN with he
  · exact goodK_sound h11 h22 hN hp hpN
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hN
    obtain ⟨hprod, hall⟩ := hN
    rw [← hprod] at hpN
    obtain ⟨k, hk, hpk⟩ := (Prime.dvd_prod_iff hp.prime).mp hpN
    exact goodK_sound h11 h22 (hall k hk) hp hpk

end Paper57.Stage2.Bound
