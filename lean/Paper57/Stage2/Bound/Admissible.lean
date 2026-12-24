import Paper57.Stage2.Bound.AdmCover
import Paper57.Stage2.Bound.AdmToric

/-!
# Paper 57, Stage 2 (track C2): the `2`-admissible primes for `11 ≤ d ≤ 22`

Manuscript `Overleaf manuscript` c179ab2, `sections/04_global.tex`: the definition of `ℓ`-admissible
(before `\label{lem:onecusp}`) for `ℓ = 2`, and the last paragraph of the proof of
`\label{cor:bound}`.

* `Admissible2 d p` (the paper's definition, `ℓ = 2`): `p` divides `#E(𝔽_{2^f})` for an elliptic
  curve `E` over `𝔽_{2^f}` with `1 ≤ f ≤ d` (mathlib: a `WeierstrassCurve` over `GaloisField 2 f`
  with `IsElliptic`, and the cardinality of its group of points `E.toAffine.Point`), or `p` divides
  `2^f - 1` or `2^f + 1` for some `1 ≤ f < d`. (The paper's `f` is a residue degree, so `f ≥ 1`;
  with `f = 0` every prime would divide `2^0 - 1 = 0`.)
* `HasseWaterhouse2` (E): for every elliptic curve over `𝔽_{2^f}`, `f ≥ 1`, the trace
  `t = 2^f + 1 - #E(𝔽_{2^f})` satisfies Hasse's bound `t² ≤ 4·2^f`, and if `t` is even (i.e. `E`
  is supersingular), then `t` is one of the supersingular traces `ssTraces f` (Deuring;
  Waterhouse, Ann. Sci. ÉNS 1969, Theorem 4.1, for `q = 2^f`).
* `admissible_bound` (F, resting on `HasseWaterhouse2`): every `2`-admissible prime `p` for `d`,
  `11 ≤ d ≤ 22`, satisfies `p ≤ B(d)`, and `p ∈ largePrimes d` if `p > 10^5`. The kernel checks
  cover every `t` with `t² ≤ 4·2^f` that is odd or supersingular, `1 ≤ f ≤ 22`, and the numbers
  `2^f ± 1`, `1 ≤ f ≤ 21` (`AdmF*.lean`, `AdmToric.lean`). For odd `t` no extra input is needed
  (the paper's remark that an ordinary curve has a point of order `2` is replaced by the parity of
  `2^f + 1 - t`, which the factor lists contain).
-/

namespace Paper57.Stage2.Bound

open Paper57 Paper57.Large

/-- `p` is `2`-admissible for `d` (Section 4.1, `ℓ = 2`). -/
def Admissible2 (d p : ℕ) : Prop :=
  (∃ f : ℕ, 1 ≤ f ∧ f ≤ d ∧ ∃ E : WeierstrassCurve (GaloisField 2 f), E.IsElliptic ∧
      p ∣ Nat.card E.toAffine.Point) ∨
  (∃ f : ℕ, 1 ≤ f ∧ f < d ∧ (p ∣ 2 ^ f - 1 ∨ p ∣ 2 ^ f + 1))

/-- Sanity check of the definition (not used): the Mersenne prime `2^17 - 1 = 131071` is
`2`-admissible for `d = 18` (and it is the listed prime `131071` of `largePrimes 18`). -/
theorem admissible2_131071 : Admissible2 18 131071 :=
  Or.inr ⟨17, by norm_num, by norm_num, Or.inl (by norm_num)⟩

/-- (E) Hasse's bound and the supersingular traces in characteristic `2` (Deuring, Waterhouse
Theorem 4.1): for every elliptic curve `E` over `𝔽_{2^f}`, `f ≥ 1`, with
`t = 2^f + 1 - #E(𝔽_{2^f})`, we have `t² ≤ 4 · 2^f`, and if `t` is even then
`t ∈ ssTraces f` (`0, ±2^{(f+1)/2}` for odd `f`; `0, ±2^{f/2}, ±2^{f/2+1}` for even `f`). -/
def HasseWaterhouse2 : Prop :=
  ∀ f : ℕ, 1 ≤ f → ∀ E : WeierstrassCurve (GaloisField 2 f), E.IsElliptic →
    ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) ^ 2 ≤ 4 * 2 ^ f ∧
    (2 ∣ ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) →
      ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) ∈ ssTraces f)

/-- The trace form of the enumeration: if `t² ≤ 4·2^f`, `t` is odd or supersingular, and the prime
`p` divides `2^f + 1 - t`, then `Concl (max f 11) p`. -/
theorem trace_concl {f p : ℕ} {t : ℤ} (h1 : 1 ≤ f) (h22 : f ≤ 22) (ht : t ^ 2 ≤ 4 * 2 ^ f)
    (hss : 2 ∣ t → t ∈ ssTraces f) (hp : p.Prime) (hpt : (p : ℤ) ∣ 2 ^ f + 1 - t) :
    Concl (dOf f) p := by
  have hT : 4 * 2 ^ f < (tMax f + 1) ^ 2 :=
    tMax_spec f (by simp only [List.mem_range'_1]; omega)
  have hT' : (4 * 2 ^ f : ℤ) < ((tMax f : ℤ) + 1) ^ 2 := by exact_mod_cast hT
  have h0 : (0 : ℤ) ≤ (tMax f : ℤ) + 1 := by positivity
  have hlo : -(tMax f : ℤ) ≤ t := by
    by_contra h
    have h' : (tMax f : ℤ) + 1 ≤ -t := by omega
    nlinarith [mul_le_mul h' h' h0 (by omega)]
  have hhi : t < tMax f + 1 := by
    by_contra h
    have h' : (tMax f : ℤ) + 1 ≤ t := by omega
    nlinarith [mul_le_mul h' h' h0 (by omega)]
  obtain ⟨fs, hfs⟩ := covered_all f h1 h22 t hlo hhi
  have hcond : condT f t = true := by
    by_cases h2 : t % 2 = 0
    · have := hss (Int.dvd_of_emod_eq_zero h2)
      simp [condT, this]
    · simp [condT, h2]
  simp only [entryOK, hcond, Bool.not_true, Bool.false_or] at hfs
  have hq : (0 : ℤ) ≤ 2 ^ f := by positivity
  have hN0 : 0 ≤ (2 : ℤ) ^ f + 1 - t := by nlinarith [sq_nonneg ((2 : ℤ) ^ f - 1)]
  have hpN : p ∣ nOf f t := by
    have h : ((nOf f t : ℕ) : ℤ) = 2 ^ f + 1 - t := Int.toNat_of_nonneg hN0
    rw [← Int.natCast_dvd_natCast, h]
    exact hpt
  exact factorsOK_sound (by simp [dOf]) (by simp [dOf]; omega) hfs hp hpN

/-- The toric part of the enumeration: a prime dividing `2^f ± 1`, `1 ≤ f ≤ 21`, satisfies
`Concl (max (f + 1) 11)`. -/
theorem toric_concl {f p : ℕ} (h1 : 1 ≤ f) (h21 : f ≤ 21) (hp : p.Prime)
    (h : p ∣ 2 ^ f - 1 ∨ p ∣ 2 ^ f + 1) : Concl (max (f + 1) 11) p := by
  have hmem : f ∈ toricCert.map Prod.fst := by
    rw [toricCert_fs]; simp only [List.mem_range'_1]; omega
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  have hok := (List.all_eq_true.mp toricCert_ok) c hc
  simp only [toricOK, Bool.and_eq_true] at hok
  have h11 : 11 ≤ max (c.1 + 1) 11 := le_max_right _ _
  have h22 : max (c.1 + 1) 11 ≤ 22 := max_le (by omega) (by omega)
  rcases h with h | h
  · exact factorsOK_sound h11 h22 hok.1 hp h
  · exact factorsOK_sound h11 h22 hok.2 hp h

/-- The enumeration of the `2`-admissible primes (last paragraph of the proof of `cor:bound`):
for `11 ≤ d ≤ 22`, every `2`-admissible prime `p` for `d` satisfies `p ≤ B(d)`, and if
`p > 10^5` then `p` is one of the primes of `large_primes.md` (`largePrimes d`). -/
theorem admissible_bound (H : HasseWaterhouse2) {d p : ℕ} (h11 : 11 ≤ d) (h22 : d ≤ 22)
    (hp : p.Prime) (ha : Admissible2 d p) :
    p ≤ boundB d ∧ (10 ^ 5 < p → p ∈ largePrimes d) := by
  rcases ha with ⟨f, hf1, hfd, E, hE, hpE⟩ | ⟨f, hf1, hfd, h⟩
  · obtain ⟨ht, hss⟩ := H f hf1 E hE
    have hpt : (p : ℤ) ∣ 2 ^ f + 1 - (2 ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) := by
      rw [sub_sub_cancel]; exact_mod_cast hpE
    exact (trace_concl hf1 (by omega) ht hss hp hpt).mono (by simp [dOf])
      (by simp [dOf]; omega) h22
  · exact (toric_concl hf1 (by omega) hp h).mono (le_max_right _ _) (by omega) h22

end Paper57.Stage2.Bound
