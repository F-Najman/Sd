import Paper57.Stage2.Global.Subcover
import Paper57.Stage3.Lemmas.FrobPt

/-!
# Paper 57, Stage 3, track B: the moduli step of `lem:subcover`

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, proof of `lem:subcover` (quoted in
`FrobPt.lean`). Stage 2 assumed the moduli step as the field `XH2Link.frob` ((O/M) with (E)), inside
the field `xh2` of `SubcoverInputs` (`Stage2/Global/Subcover.lean`). Here `XH2LinkB` replaces `frob`
by the data `fd z : FrobPt` of each non-cuspidal closed point `z` of `(X_H)_{𝔽₂}` and the facts
`FrobPt.Valid` ((M) moduli interpretation: `P` of order `p`, `εF(P) = bP` with `b ∈ H̃`; (E) the
characteristic polynomial of `εF` and the positivity of the degree form), and the conclusions of
the moduli step (`t² ≤ 4q`, `b² - tb + q ≡ 0 (mod p)`) are proved (`FrobPt.Valid.arith`).

* `XH2LinkB.toLink : XH2Link R M p h`;
* `xh2_of`: the field `SubcoverInputs.xh2` from `XH2LinkB` at the three primes.
-/

namespace Paper57.Stage3.Lemmas.SubcoverMod

open Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global

/-- `XH2Link` with the moduli step `frob` replaced by the narrower data and facts `fd`, `fd_valid`
(the other fields are those of `XH2Link`). -/
structure XH2LinkB {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} (R : RedModel X F)
    (M : XH2 Q F) (p h : ℕ) : Type 1 where
  /-- (M) closed points have positive degree -/
  deg_pos : ∀ z : M.Pt p, 0 < M.deg z
  /-- (M) reduction preserves degree -/
  red_deg : ∀ z : (Q.XH p).Cl, ((M.red z).map M.deg).sum = (Q.XH p).deg z
  /-- (M) reduction commutes with `X₁(p) → X_H` (`[LL, Corollary 4.10]`) -/
  red_over : ∀ (x : X.Cl p), ∀ y ∈ R.red x, M.pi y ∈ M.red (Q.piH p x)
  /-- (M) the points above the reductions of the rational cusps of `X_H` are the `𝔽₂`-rational
  cusps -/
  above_rat : ∀ y : F.Pt p, M.kind (M.pi y) = FKind.ratCusp → F.kind y = FKind.ratCusp
  /-- data: for a non-cuspidal closed point `z` of degree `j`, the moduli data `(E(𝔽̄_q), P, εF, b,
  t)` over `𝔽_q`, `q = 2^j` (junk at the cusps) -/
  fd : M.Pt p → FrobPt
  /-- (M) moduli interpretation and (E) `ψ² - tψ + q = 0`, `deg(m - nψ) ≥ 0`, see `FrobPt.Valid`
  (with `H̃` the subgroup of order `2h` of `(ℤ/p)^×`) -/
  fd_valid : ∀ z : M.Pt p, (M.kind z = FKind.ordinary ∨ M.kind z = FKind.supersingular) →
    (fd z).Valid p h (2 ^ M.deg z)
  /-- (M) the degree of the non-rational cusps (as in `XH2Link.cusp_deg`) -/
  cusp_deg : ∀ z : M.Pt p, M.kind z = FKind.nonRatCusp → (2 ^ M.deg z) ^ (2 * h) % p = 1

/-- `XH2Link` from `XH2LinkB`: the moduli step `frob` is proved. -/
theorem XH2LinkB.toLink {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model}
    {R : RedModel X F} {M : XH2 Q F} {p h : ℕ} (L : XH2LinkB R M p h) : XH2Link R M p h where
  deg_pos := L.deg_pos
  red_deg := L.red_deg
  red_over := L.red_over
  above_rat := L.above_rat
  frob z hz := by
    have hv := L.fd_valid z hz
    obtain ⟨ht, hdiv⟩ := hv.arith
    exact ⟨(L.fd z).b, (L.fd z).t, hv.b_lt, hv.b_mem, by exact_mod_cast ht,
      by exact_mod_cast hdiv⟩
  cusp_deg := L.cusp_deg

/-- **The field `SubcoverInputs.xh2`** from `XH2LinkB` at the three primes of `subcoverData`. -/
theorem xh2_of {X : X1Model} {G : X1Geom X} {Q : X1Quot G} {F : F2Model} {R : RedModel X F}
    {M : XH2 Q F} (h : ℕ → ℕ) (L : ∀ t ∈ subcoverData, XH2LinkB R M t.2.1 (h t.2.1)) :
    ∀ t ∈ subcoverData, XH2Link R M t.2.1 (h t.2.1) :=
  fun t ht => (L t ht).toLink

end Paper57.Stage3.Lemmas.SubcoverMod
