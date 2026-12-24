import Mathlib.Tactic

/-!
# Paper 57, Stage 1: the `L_p` test of Proposition 4.11, kernel-checkable form

Derickx, Najman and Stoll, manuscript `Overleaf manuscript` at commit `c179ab2`,
`sections/04_global.tex`, proof of `\label{prop:large}`.

For a prime `p` let `m = (p-1)/2`, let `C_p` be the set of character orders `n ∣ m` certified
non-strange by `lem:nonstrange`, and let `L_p` be the lcm of the divisors of `m` that are not in
`C_p`. The paper checks that `m / L_p` does not divide `d` for the `3059` pairs `(d, p)`.

A `Row` records one prime `p`, a factorization `fac` of `m` (a list of pairs `(q, a)`), the
certified orders `cert` and the degrees `ds` for which `p` is one of the primes of `cor:bound`.
The factorization is *not* trusted: `rowCheck` checks in the kernel that every `q` is prime (trial
division, `isPrimeB`) and that `∏ q^a = m`. From it `divsOf` lists (a superset of, in fact exactly)
the divisors of `m`, so `rowL r` is the paper's `L_p`. The soundness lemma `Row.key` turns
`rowCheck r = true` into the mathematical statement used in the proof of `prop:large`.

Everything here is ordinary structural recursion, evaluated by `decide +kernel` in the data files.
-/

namespace Paper57
namespace Large

/-- One prime `p` of the `L_p` test: a factorization of `m = (p-1)/2` (pairs `(q, a)` meaning
`q ^ a`), the certified non-strange character orders, and the degrees `d` for which `p` is one of
the listed primes of `cor:bound`. -/
structure Row where
  p : ℕ
  fac : List (ℕ × ℕ)
  cert : List ℕ
  ds : List ℕ

/-- Trial division: `trialDiv n f k = true` means that no `j` with `k ≤ j` and `j * j ≤ n`
divides `n` (with `f` steps of fuel). -/
def trialDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, k => n < k * k || (n % k != 0 && trialDiv n f (k + 1))

/-- A primality test by trial division (sound, see `isPrimeB_prime`). -/
def isPrimeB (n : ℕ) : Bool := 2 ≤ n && trialDiv n n 2

/-- `∏ q ^ a`. -/
def prodOf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, a) :: fs => q ^ a * prodOf fs

/-- The products `∏ q ^ b` with `b ≤ a`. -/
def divsOf : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (q, a) :: fs => (List.range (a + 1)).flatMap fun k => (divsOf fs).map (q ^ k * ·)

/-- The lcm of a list. -/
def lcmList (l : List ℕ) : ℕ := l.foldr Nat.lcm 1

/-- `L_p`: the lcm of the divisors of `m` that are not certified. -/
def rowL (r : Row) : ℕ := lcmList ((divsOf r.fac).filter fun n => !(r.cert.contains n))

/-- `m = (p-1)/2`. -/
def rowM (r : Row) : ℕ := (r.p - 1) / 2

/-- The check for one prime: the factorization is a factorization of `m` into primes, `m > 0`,
`L_p ∣ m` (used in `Row.key`: it excludes `m / L_p = 0`; it holds since `L_p` is an lcm of divisors of
`m`), and `m / L_p` does not divide `d` for each listed degree `d`. -/
def rowCheck (r : Row) : Bool :=
  r.fac.all (fun x => isPrimeB x.1) && prodOf r.fac == rowM r && 0 < rowM r &&
    rowM r % rowL r == 0 && r.ds.all fun d => d % (rowM r / rowL r) != 0

/-! ## Soundness -/

theorem trialDiv_spec (n : ℕ) :
    ∀ f k, trialDiv n f k = true → ∀ j, k ≤ j → j * j ≤ n → ¬ j ∣ n := by
  intro f
  induction f with
  | zero => intro k h; simp [trialDiv] at h
  | succ f ih =>
    intro k h j hkj hjn
    simp only [trialDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (lt_of_lt_of_le h (Nat.mul_le_mul hkj hkj)) (not_lt.2 hjn)
    · rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (k + 1) h2 j hlt hjn

theorem isPrimeB_prime {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun j hj hjs => trialDiv_spec n n 2 h.2 j hj (Nat.le_sqrt.1 hjs)⟩

theorem mem_divsOf {fs : List (ℕ × ℕ)} (hp : ∀ x ∈ fs, x.1.Prime) {n : ℕ}
    (hn : n ∣ prodOf fs) : n ∈ divsOf fs := by
  induction fs generalizing n with
  | nil =>
    simp only [prodOf, Nat.dvd_one] at hn
    simp [divsOf, hn]
  | cons x fs ih =>
    obtain ⟨q, a⟩ := x
    simp only [prodOf] at hn
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hn
    have hq : q.Prime := hp (q, a) List.mem_cons_self
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hq).1 hy
    have hz' := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hz
    simp only [divsOf, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, by omega, z, hz', rfl⟩

theorem dvd_lcmList {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ∣ lcmList l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [lcmList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.dvd_lcm_left _ _
    · exact (ih hx).trans (Nat.dvd_lcm_right _ _)

/-- The soundness of `rowCheck`, in the form used in the proof of `prop:large`: let `Strange n`
be any predicate on character orders such that every `n` with `Strange n` divides `m`, no
certified `n` satisfies it, and `s` divides every common multiple of the `n` with `Strange n`.
Then `m / s` divides none of the degrees `d` of the row. -/
theorem Row.key {r : Row} (h : rowCheck r = true) (Strange : ℕ → Prop) (s : ℕ)
    (hdvd : ∀ n, Strange n → n ∣ rowM r) (hcert : ∀ n ∈ r.cert, ¬ Strange n)
    (hstr : ∀ k, (∀ n, Strange n → n ∣ k) → s ∣ k) :
    ∀ d ∈ r.ds, ¬ rowM r / s ∣ d := by
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hprime, hprod⟩, hpos⟩, hmod⟩, hds⟩ := h
  have hprime' : ∀ x ∈ r.fac, x.1.Prime := fun x hx => isPrimeB_prime (hprime x hx)
  have hsm : s ∣ rowM r := hstr _ hdvd
  have hsL : s ∣ rowL r := by
    apply hstr
    intro n hn
    apply dvd_lcmList
    rw [List.mem_filter]
    refine ⟨mem_divsOf hprime' (hprod ▸ hdvd n hn), ?_⟩
    by_cases hc : n ∈ r.cert
    · exact absurd hn (hcert n hc)
    · simpa using hc
  intro d hd hdiv
  have hLm : rowL r ∣ rowM r := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨a, ha⟩ := hLm
  obtain ⟨b, hb⟩ := hsL
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsm hpos
  have hL0 : 0 < rowL r := Nat.pos_of_dvd_of_pos ⟨a, ha⟩ hpos
  have hb0 : 0 < b := by rcases Nat.eq_zero_or_pos b with h0 | h0 <;> simp_all
  have h1 : rowM r / rowL r = a := by rw [ha, Nat.mul_div_cancel_left _ hL0]
  have h2 : rowM r / s = b * a := by
    rw [ha, hb, Nat.mul_assoc, Nat.mul_div_cancel_left _ hs0]
  apply hds d hd
  rw [h1]
  exact Nat.mod_eq_zero_of_dvd ((Dvd.intro_left b h2.symm).trans hdiv)

end Large
end Paper57
