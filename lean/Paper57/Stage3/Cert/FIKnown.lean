import Paper57.Stage3.Cert.Known37
import Paper57.Stage3.Cert.Known43
import Paper57.Stage2.FI.Core

/-!
# Paper 57, Stage 3, track C: the records `FI37` and `FI43` from (M) identifications and kernel checks

Stage 2's (F) records `Paper57.Stage2.FI.FI37 FD E` (`audit11/decic37.log` line 5) and
`Paper57.Stage2.FI.FI43 FD E` (`degree16/auxiliary_verified.json`, `known43_cusp_patterns = 231`)
(fields `fi37`, `fi43` of `FIInputs` and of track A's `FIInputs9`) are proved here (`fi37_of`,
`fi43_of`) from

* the (M) identifications `Ident37 FD E`, `Ident43 FD E` below: the cotangent matrix of `f_{t,d}` at
  `y + C'` (`y` in the orbit `O10b_37`, resp. `O₁₄` at `43`, `C'` rational cuspidal of degree `1`,
  resp. `2`) is, after the transport by the diamond operator taking `y` to the point `S̄` of the archive's
  computation (it commutes with `t` and permutes the rational cusps), one of the explicit matrices of
  `Known37.lean`, resp. `Known43.lean`;
* the kernel theorems `K37.check37` (`18` rank conditions, `11` vectors each) and `K43.check43`
  (`231` rank conditions, `16` vectors each).

What is left of each record is the (M) identification, which includes the `Δ(p)`-transport that the
Stage 2 records folded in.
-/

namespace Paper57.Stage3.Cert

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI

/-- (M) **The identification at `37`** (`knownTable`, key `key37`, `X_H = X₁(37)`, `t = ⟨2⟩ - 1`). -/
structure Ident37 {X : X1Model} {F : F2Model} (FD : FIData X F) (E : ExcSets F) : Prop where
  /-- (M) the `𝔽₂`-rational cusps of `X₁(37)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ c : F.Pt 37, F.kind c = FKind.ratCusp → F.deg c = 1
  /-- (E/O)+(M) (with the Δ-transport and the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track C) for `y ∈ O10b_37` (`y = ⟨a⟩S̄`, `S̄` the decic point of `audit11/decic37.m`) and a rational
  cusp `c`, the transport by `⟨a⟩⁻¹` takes `y + c` to `S̄ + c_l`, `c_l` the `l`-th rational cusp of
  `decic37.m` (`rats`); the matrix of the cotangent map of `f_{t,11}` at `S̄ + c_l` (on the image of
  `t`, dimension `38`) is `[DecicJets | CuspJets[l]]` (`K37.vecs l`); if it has rank `11`, `f_{t,11}`
  is a formal immersion at `y + c` -/
  ident : ∀ y ∈ E.O10b_37, ∀ c : F.Pt 37, F.kind c = FKind.ratCusp → ∃ l < 18,
    (LinearIndependent (ZMod 2) (fun i : Fin (K37.vecs l).length => bv ((K37.vecs l).get i)) →
      FD.FormalImm 37 key37 (FD.pushFD key37 ({y} + {c})))

/-- (M) **The identification at `43`** (`knownTable`, key `key43`, `X_H = X₁(43)`,
`t = T₂(T_q - ⟨q⟩ - 1)`, `q = 3, 5, 7`). -/
structure Ident43 {X : X1Model} {F : F2Model} (FD : FIData X F) (E : ExcSets F) : Prop where
  /-- (M) the `𝔽₂`-rational cusps of `X₁(43)_{𝔽₂}` have degree `1` -/
  deg1 : ∀ c : F.Pt 43, F.kind c = FKind.ratCusp → F.deg c = 1
  /-- (E/O)+(M) (with the Δ-transport and the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track C) for `y ∈ O₁₄` (`y = ⟨a⟩S̄`, `S̄` the source `91` of `degree16/known43_cot.m`) and rational
  cusps `c, c'`, the transport by `⟨a⟩⁻¹` takes `y + c + c'` to `S̄ + c_j + c_k` (`c_k = D^k c₀`,
  `j ≤ k`); the matrix of the cotangent map of `f_{t,16}` there is `K43.vecs j k` (the point matrix and
  the jets of `c_j + c_k`); if it has rank `16`, `f_{t,16}` is a formal immersion at `y + c + c'` -/
  ident : ∀ y ∈ E.O14_43, ∀ c c' : F.Pt 43, F.kind c = FKind.ratCusp → F.kind c' = FKind.ratCusp →
    ∃ j k, j ≤ k ∧ k < 21 ∧
      (LinearIndependent (ZMod 2) (fun i : Fin (K43.vecs j k).length => bv ((K43.vecs j k).get i)) →
        FD.FormalImm 43 key43 (FD.pushFD key43 ({y} + {c, c'})))

theorem card_of_divDeg {F : F2Model} {p : ℕ} (hdeg1 : ∀ c : F.Pt p, F.kind c = FKind.ratCusp → F.deg c = 1)
    (C' : Multiset (F.Pt p)) (hC : ∀ c ∈ C', F.kind c = FKind.ratCusp) :
    F.divDeg C' = Multiset.card C' := by
  unfold F2Model.divDeg
  rw [Multiset.map_congr rfl (g := fun _ => 1) (fun c hc => hdeg1 c (hC c hc))]
  simp

/-- **`FI37` from the (M) identification and the kernel checks.** -/
theorem fi37_of {X : X1Model} {F : F2Model} {FD : FIData X F} {E : ExcSets F} (I : Ident37 FD E) :
    FI37 FD E := by
  intro y hy C' hC hdeg
  rw [card_of_divDeg I.deg1 C' hC] at hdeg
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hdeg
  obtain ⟨l, hl, h⟩ := I.ident y hy c (hC c (by simp))
  exact h (K37.check37 l hl)

/-- **`FI43` from the (M) identification and the kernel checks.** -/
theorem fi43_of {X : X1Model} {F : F2Model} {FD : FIData X F} {E : ExcSets F} (I : Ident43 FD E) :
    FI43 FD E := by
  intro y hy C' hC hdeg
  rw [card_of_divDeg I.deg1 C' hC] at hdeg
  obtain ⟨c, c', rfl⟩ := Multiset.card_eq_two.mp hdeg
  obtain ⟨j, k, hjk, hk, h⟩ := I.ident y hy c c' (hC c (by simp)) (hC c' (by simp))
  exact h (K43.check43 j k hjk hk)

end Paper57.Stage3.Cert
