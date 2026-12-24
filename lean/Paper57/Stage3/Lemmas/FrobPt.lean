import Mathlib

/-!
# Paper 57, Stage 3, track B: the moduli step over a finite field (general)

Manuscript `Overleaf manuscript` (d0a14d8), proof of `lem:subcover` (`sections/04_global.tex`), reused in
the proof of `lem:Y73` (`sections/06_exceptions.tex`):

> […] suppose that a non-cuspidal point of `X_H` modulo `ℓ` is defined over `𝔽_q`. It is the image of
> a pair `(E, P)`, and as `j(E) ∈ 𝔽_q` we can take `E` to be defined over `𝔽_q`. Let `F` be the
> `q`-power Frobenius endomorphism of `E`. As the point is defined over `𝔽_q`, the pair `(E, F(P))`
> is isomorphic to `(E, bP)` for some `b ∈ H̃`, so there is an automorphism `ε` of `E` with
> `εF(P) = bP`. The endomorphism `εF` has degree `q`, so it satisfies `(εF)² - t εF + q = 0` for an
> integer `t` with `t² ≤ 4q`, and applying this to `P` gives `b² - t b + q ≡ 0 (mod p)`.

`FrobPt` packages the data `(E(𝔽̄_q), P, ψ = εF, b, t)` of such a point, and `FrobPt.Valid` the facts
about them: (M) `P` has order `p`, `ψ(P) = bP` with `b ∈ H̃` (the moduli interpretation), and (E)
`ψ² - tψ + q = 0` on `E(𝔽̄_q)` and the positivity of the degree form `deg(m - nψ) = m² - tmn + qn²`
(`[Silverman, Theorem III.6.2 and Corollary III.6.3, Lemma V.1.2]`; `ψ` has degree `q` and trace `t`).
`FrobPt.Valid.arith` proves the two conclusions of the paper: `t² ≤ 4q` (take `m = t`, `n = 2`) and
`b² - t b + q ≡ 0 (mod p)` (apply the relation to `P`).
-/

namespace Paper57.Stage3.Lemmas

/-- The data of the moduli step at a non-cuspidal point over `𝔽_q`: the group `E(𝔽̄_q)`, the point
`P`, the endomorphism `ψ = εF`, the element `b` and the trace `t` of `ψ`. -/
structure FrobPt : Type 1 where
  /-- `E(𝔽̄_q)` -/
  EP : Type
  [grp : AddCommGroup EP]
  /-- the point `P` of order `p` -/
  P : EP
  /-- `ψ = εF` on `E(𝔽̄_q)` -/
  psi : EP →+ EP
  /-- `b ∈ H̃` with `ψ(P) = bP` -/
  b : ℕ
  /-- the trace of `ψ` -/
  t : ℤ

attribute [instance] FrobPt.grp

/-- The facts of the moduli step for a point over `𝔽_q` of `X_H` modulo `ℓ`, where `H̃ ⊆ (ℤ/p)^×` is
the subgroup of order `2h` (i.e. `b^{2h} ≡ 1 (mod p)`). Categories: (M) moduli interpretation, (E)
external theorem. -/
structure FrobPt.Valid (A : FrobPt) (p h q : ℕ) : Prop where
  /-- (M) `P` has order `p` -/
  P_order : addOrderOf A.P = p
  /-- (M) `(E, F(P)) ≅ (E, bP)`, i.e. `εF(P) = bP` -/
  psiP : A.psi A.P = A.b • A.P
  /-- (M) `b` is reduced modulo `p` -/
  b_lt : A.b < p
  /-- (M) `b ∈ H̃` (the point is defined over `𝔽_q` on `X_H`) -/
  b_mem : A.b ^ (2 * h) % p = 1
  /-- (E) `ψ` has degree `q` and trace `t`, so `ψ² - tψ + q = 0` in `End(E)`
  (`[Silverman, Theorem III.6.2 and Corollary III.6.3]`), in particular on `E(𝔽̄_q)` -/
  charpoly : ∀ Q : A.EP, A.psi (A.psi Q) - A.t • A.psi Q + (q : ℤ) • Q = 0
  /-- (E) the degree is a positive quadratic form on `End(E)`: `deg(m - nψ) = m² - tmn + qn² ≥ 0`
  (`[Silverman, Corollary III.6.3, Lemma V.1.2]`) -/
  deg_form : ∀ m n : ℤ, 0 ≤ m ^ 2 - A.t * m * n + q * n ^ 2

/-- **The conclusions of the moduli step**: `t² ≤ 4q` and `b² - t b + q ≡ 0 (mod p)`. -/
theorem FrobPt.Valid.arith {A : FrobPt} {p h q : ℕ} (hA : A.Valid p h q) :
    A.t ^ 2 ≤ 4 * q ∧ ((A.b : ℤ) ^ 2 - A.t * A.b + q) % (p : ℤ) = 0 := by
  constructor
  · have := hA.deg_form A.t 2
    nlinarith
  · have h0 : ((A.b : ℤ) ^ 2 - A.t * A.b + q) • A.P = 0 := by
      have := hA.charpoly A.P
      rw [hA.psiP, map_nsmul, hA.psiP] at this
      rw [← this]
      simp only [add_smul, sub_smul, sq, mul_smul, natCast_zsmul]
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0
    rw [hA.P_order] at hd
    exact Int.emod_eq_zero_of_dvd hd

end Paper57.Stage3.Lemmas
