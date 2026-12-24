import Paper57.Stage2.Stab.Core
import Paper57.Stage2.Hecke.Lemma

/-!
# Paper 57, Stage 2, track A3: degenerate-model tests for the inputs of `lem:hecke`

Kernel-checked consequences of the inputs for the degenerate choices of the abstract objects named
in the task (`Principal := False/True`, `Pic = 0`, `A_q = 0`):

* `principal_zero`: `H.Principal 0`. So `Principal := False` violates `HeckeNew` (the field
  `principal_of_cls` at `B = 0`). `Principal := True` satisfies `principal_of_cls` and makes the
  conclusion trivially true; it is excluded by track A's sieve records (F), which assert that
  specific divisors `α A_q Z` are not principal, not by `HeckeNew`.
* `no_witness_of_pic_trivial`: if `Pic(X₁(p))` over `ℚ` is trivial, there is no point of order `p`
  at all (`HeckeShared`: `pdeg_cls` and `deg_pos`); so `Pic = 0` over `ℚ` (which would make
  `torsion_b` vacuous) is excluded whenever the conclusion is not vacuous.
* `principal_of_picF_trivial`: if `Pic(X₁(p)_{𝔽₂})` is trivial, `principal_of_cls` alone makes
  every divisor principal. So in that model the (M) field `principal_of_cls` carries the
  conclusion; `picF_nontrivial` shows that A2's `StabInputs` (with `RedLink`) excludes it: for
  `⟨a⟩ ≠ ±1` with `(⟨a⟩ - 1) J₁(p)(ℚ)` finite, `gon p > 1` and a rational cusp, `PicF p` is not
  trivial (`lem:stabgen` with `D = c`, `C = 0`, and `lem:torsion` d)). The hypotheses of
  `picF_nontrivial` (`⟨a⟩ ≠ ±1` with `(⟨a⟩ - 1) J₁(p)(ℚ)` finite, `gon p > 1`) are not discharged
  in Lean at the primes of Table 4 (review 2026-12-23, S2); at a prime with a non-principality
  record, the contrapositive of `principal_of_cls` already gives `PicF p ≠ 0` (see
  `review/stage2-scratch-A3/T2.lean`, `L4_cls_ne_zero`).
* `A_eq_zero_of_Tq_trivial`: if `T_q y = y + q⟨q⟩y` on `X₁(p)_{𝔽₂}` (so `A_q = 0` on `Pic`, the
  "`A_q = 0`" degeneration), then `H.A q = 0` (`A_def`) and every `α A_q Z` is `0`, hence principal
  (`alphaDiv_principal_of_Tq_trivial`): this contradicts every non-principality record of track A.
  `H.A = 0` itself is allowed by `HeckeNew` and gives a true conclusion (`Principal 0`).
-/

namespace Paper57.Stage2.Hecke

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Stab

variable {X : X1Model} {F : F2Model} {R : RedModel X F} {H : HeckeF2 F} {P : X1Pic X}
  {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}

/-- `0` is principal; so `Principal := False` violates `HeckeNew`. -/
theorem principal_zero (I : HeckeNew R H P RC RP T) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    H.Principal (0 : F.Div p) :=
  I.principal_of_cls p hp h5 0 (map_zero _)

/-- `Principal := False` is impossible. -/
theorem not_heckeNew_of_principal_false (I : HeckeNew R H P RC RP T)
    (hfalse : ∀ {p : ℕ} (B : F.Div p), ¬ H.Principal B) : False :=
  hfalse _ (principal_zero I (p := 5) (by norm_num) le_rfl)

/-- If `Pic(X₁(p))` over `ℚ` is trivial, there is no point of order `p`. -/
theorem no_witness_of_pic_trivial (S : HeckeShared R P RC RP) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (htriv : ∀ c : P.Pic p, c = 0) {d : ℕ} (w : PointOfOrder d p) : False := by
  have h := S.pdeg_cls hp h5 (X.pt w)
  rw [htriv (P.cls (X.pt w)), map_zero] at h
  have := S.hX.deg_pos (X.pt w)
  omega

/-- If `Pic(X₁(p)_{𝔽₂})` is trivial, `principal_of_cls` makes every divisor principal. -/
theorem principal_of_picF_trivial (I : HeckeNew R H P RC RP T) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (htriv : ∀ c : RP.PicF p, c = 0) (B : F.Div p) : H.Principal B :=
  I.principal_of_cls p hp h5 B (htriv _)

/-- A2's `StabInputs` (with `RedLink`) excludes a trivial `Pic(X₁(p)_{𝔽₂})`: for `⟨a⟩ ≠ ±1` with
`(⟨a⟩ - 1) J₁(p)(ℚ)` finite, `gon p > 1` and a rational cusp `c`, `PicF p` has a nonzero element.
(`lem:stabgen` with `D = c`, `C = 0`: otherwise `⟨a⟩ c = c`, against the free action.) -/
theorem picF_nontrivial (S : StabInputs X F R) {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬ p ∣ a) (ha1 : ¬ (a % p = 1 ∨ a % p = p - 1)) (hfin : S.P.DiamondFinite p a)
    (hg : 1 < S.gon p) {c : X.Cl p} (hc : S.RC.IsRat c) : ¬ ∀ z : S.RP.PicF p, z = 0 := by
  intro htriv
  have hRC := S.ratCusp p hp h5
  have h1p : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hfin' : (alphaH S.P p [a] [1] '' S.P.J p).Finite := by
    have : ⇑(alphaH S.P p [a] [1]) = fun c => S.P.diaP p a c - c := by
      funext c
      simp [alphaH, sumH, S.picDia.diaP_one hp h5]
    rw [this]; exact hfin
  have key := stabgen S.pic S.geom (S.redPic p hp h5) S.closed hp h5 (gs := [a]) (gs' := [1]) rfl
    (by simpa using ha) (by simpa using h1p) hfin' {c} 0
    (by rw [htriv (S.RP.divClsF _), htriv (S.RP.divClsF _)])
    (by simp [X1Model.divDeg, hRC.rat_deg _ hc]; exact hg)
  simp only [actD_singleton, map_dia_one S.geom hp h5, Multiset.map_singleton,
    Multiset.map_zero, add_zero] at key
  exact ha1 (hRC.rat_free a c ha hc (Multiset.singleton_inj.mp key))

theorem divOf_replicate {p : ℕ} (n : ℕ) (z : F.Pt p) :
    F.divOf (Multiset.replicate n z) = (n : ℤ) • Finsupp.single z 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, F2Model.divOf_cons, ih]
    push_cast
    rw [add_smul, one_smul, add_comm]

/-- If `T_q y = y + q⟨q⟩y` for every closed point of `X₁(p)_{𝔽₂}`, then `H.A q = 0`. -/
theorem A_eq_zero_of_Tq_trivial (I : HeckeNew R H P RC RP T) {p q : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (htriv : ∀ y : F.Pt p, T.TqF q y = y ::ₘ Multiset.replicate q (F.dia q y)) (B : F.Div p) :
    H.A q B = 0 := by
  induction B using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single y n =>
    have h1 : H.A q (Finsupp.single y 1) = 0 := by
      rw [I.A_def p hp h5 q hq hq2 hqp y, htriv, F2Model.divOf_cons]
      rw [divOf_replicate]; abel
    have : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_zsmul, h1, smul_zero]

/-- In that degenerate model every `α A_q Z` is principal (contradicting track A's records). -/
theorem alphaDiv_principal_of_Tq_trivial (I : HeckeNew R H P RC RP T) {p q : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (htriv : ∀ y : F.Pt p, T.TqF q y = y ::ₘ Multiset.replicate q (F.dia q y)) (a : ℕ)
    (α : List (ℤ × ℕ)) (Z : Multiset (F.Pt p)) : H.Principal (H.alphaDiv a α q Z) := by
  have h0 : H.alphaDiv a α q Z = 0 := by
    unfold HeckeF2.alphaDiv
    rw [A_eq_zero_of_Tq_trivial I hp h5 hq hq2 hqp htriv]
    simp
  rw [h0]; exact principal_zero I hp h5

end Paper57.Stage2.Hecke
