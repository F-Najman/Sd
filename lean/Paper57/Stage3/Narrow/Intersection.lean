import Mathlib
import Paper57.Stage2.Bound.RankBasic

/-!
# Paper 57, Stage 3, track D: `lem:intersection` (`ℓ = 2`) from narrower inputs

Manuscript `Overleaf manuscript` (d0a14d8), `sections/04_global.tex`, `lem:intersection` and its proof:

> By [DKSS, Lemma 6.7] the entries of the matrix are, up to sign, the intersection numbers of
> `L_n e ∈ H₁(X₀(p), ℤ)` with the modular symbols `{0, a/M}`, so `L_1e, …, L_me` are linearly
> independent in `H₁(X₀(p), 𝔽_ℓ)`. The `ℤ`-span of `L_1, …, L_m` is the same as that of
> `(T₂ - 3)T_1, …, (T₂ - 3)T_m`, and `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)` (see the proofs of [DKSS, Corollaries
> 6.4 and 6.6]). So if `Σ λ_n T_n e ∈ ℓ𝕋e` with `λ_n ∈ ℤ`, then `Σ λ_n (T₂ - 3)T_n e ∈ ℓH₁(X₀(p), ℤ)`,
> and hence all the `λ_n` are divisible by `ℓ`.

This module proves the field `CorBoundInputs4.intersection` (`Stage3/Final.lean`, category (E/O);
Stage 2's `CorBoundInputs.intersection`) from `IntersectionInputs W` (theorem `intersection_of`,
exactly the field type, for any predicate `W = WindIndep`).

The cited inputs are separated from the argument: (E) `[DKSS, Lemma 6.7]` (the intersection numbers,
allowed up to sign entry by entry), (E) `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)` (`[DKSS, p. 289]`, proofs of
Corollaries 6.4 and 6.6), (E) the relation `(T₂ - 3)T'_n = L_n - [2 ∣ n] L_{n/2}` (`[DKSS, display after
Definition 6.5]`), (E) integrality of the intersection pairing, and (M) the meaning of `W p m`.
Here `T'_n = Σ_{k ∣ n} μ(n/k) T_k` and `L_n = T'_{2n} - 2T'_n` are *defined* (`Tpe`, `Le`) from the
vectors `T_n e`. Proved here: the span argument mod `2` (`L_n e ≡ (T₂ - 3)T'_n e + L_{n/2} e`, so by
induction the images of `L_1e, …, L_me` in `𝔽₂^{(ℤ/M)^×}` (intersection numbers mod `2`) lie in the
span of the images of `(T₂ - 3)T_1e, …, (T₂ - 3)T_me`; the former are independent by the rank
hypothesis, so the latter are independent by a dimension count), and the final step (reduce
`Σ λ_n (T₂ - 3)T_n e = 2(T₂ - 3)x` modulo `2`).
-/

namespace Paper57.Stage3.Narrow.Intersection

open Paper57.Stage2.Bound

/-- Data for `lem:intersection` at each prime `p` (and odd prime `M`):
* `V p` is `H₁(X₀(p), ℚ)` (as an additive group) and `H p ⊆ V p` is `H₁(X₀(p), ℤ)`;
* `Te p n = T_n e`, `e` the winding element, and `TE p = 𝕋e ⊆ V p`;
* `op p` is the Hecke operator `T₂ - 3` on `V p`;
* `ip p M a` is the intersection number with the modular symbol `{0, a/M}` (extended `ℚ`-linearly
  from `H₁(X₀(p), ℤ)`). -/
structure IntersectionData : Type 1 where
  /-- `H₁(X₀(p), ℚ)` -/
  V : ℕ → Type
  [grpV : ∀ p, AddCommGroup (V p)]
  /-- `H₁(X₀(p), ℤ)` -/
  H : (p : ℕ) → AddSubgroup (V p)
  /-- `T_n e` -/
  Te : (p : ℕ) → ℕ → V p
  /-- `𝕋e` -/
  TE : (p : ℕ) → AddSubgroup (V p)
  /-- `T₂ - 3` -/
  op : (p : ℕ) → V p →+ V p
  /-- the intersection number with `{0, a/M}` -/
  ip : (p M : ℕ) → (ZMod M)ˣ → V p →+ ℚ

attribute [instance] IntersectionData.grpV

namespace IntersectionData

variable (D : IntersectionData)

/-- `T'_n e = Σ_{k ∣ n} μ(n/k) T_k e` (`[DKSS, Definition 6.5]`). -/
noncomputable def Tpe (p n : ℕ) : D.V p :=
  ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) • D.Te p x.2

/-- `L_n e = T'_{2n} e - 2T'_n e` (`[DKSS, Definition 6.5]`). -/
noncomputable def Le (p n : ℕ) : D.V p := D.Tpe p (2 * n) - 2 • D.Tpe p n

end IntersectionData

/-- The narrower inputs of `lem:intersection` (`ℓ = 2`) for a predicate `W` (`WindIndep`).
Categories: (E) external theorem with pinpoint, (M) model link. -/
structure IntersectionInputs (W : ℕ → ℕ → Prop) : Type 1 where
  /-- the data -/
  D : IntersectionData
  /-- (M) `T_n e ∈ 𝕋e` -/
  T_mem : ∀ p n : ℕ, 1 ≤ n → D.Te p n ∈ D.TE p
  /-- (E) `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)` (`[DKSS, p. 289]`: `T₂ - 3` sends `e` into `H₁(X₀(p)(ℂ), ℤ)`,
  and `H₁(X₀(p)(ℂ), ℤ)` is `𝕋`-stable; used as in the proofs of `[DKSS, Corollaries 6.4 and 6.6]`) -/
  op_int : ∀ p : ℕ, p.Prime → ∀ x ∈ D.TE p, D.op p x ∈ D.H p
  /-- (E) `(T₂ - 3)T'_n = L_n` for odd `n` and `L_n - L_{n/2}` for even `n` (`[DKSS, p. 290, the
  display after Definition 6.5]`, from `T₂T_k = T_{2k}` (`k` odd), `T_{2k} + 2T_{k/2}` (`k` even),
  valid for `p ≠ 2`), applied to `e` -/
  rel : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n : ℕ, 1 ≤ n →
    D.op p (D.Tpe p n) = D.Le p n - if Even n then D.Le p (n / 2) else 0
  /-- (E) the intersection pairing on `H₁(X₀(p)(ℂ), ℤ)` is `ℤ`-valued (`[DKSS, p. 289]`), and
  `{0, a/M} ∈ H₁(X₀(p)(ℂ), ℤ)` for `p ∤ M` (the cusp `a/M` is `Γ₀(p)`-equivalent to `0`, `[DKSS,
  p. 290]`) -/
  ip_int : ∀ p M : ℕ, p.Prime → M.Prime → p ≠ M → ∀ (a : (ZMod M)ˣ), ∀ h ∈ D.H p,
    ∃ z : ℤ, D.ip p M a h = z
  /-- (E) `[DKSS, Lemma 6.7]` (`M ≥ 3` odd, `p > 2mM` prime, `pu ≡ 1 (mod M)`, `1 ≤ n ≤ m`, `a`
  prime to `M`): `L_n e • {0, a/M} = ε_M(na) - ε_M(nu/a)`; allowed here up to sign, entry by entry
  (the paper says "up to sign") -/
  dkss67 : ∀ m M p : ℕ, 1 ≤ m → M.Prime → M ≠ 2 → m < M → p.Prime → 2 * m * M < p →
    ∀ u : ZMod M, (p : ZMod M) * u = 1 → ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ a : (ZMod M)ˣ,
      D.ip p M a (D.Le p n) = (epsEntry M u n a : ℚ) ∨ D.ip p M a (D.Le p n) = -(epsEntry M u n a : ℚ)
  /-- (M) the meaning of `W p m` (`CorBoundInputs.WindIndep`): `T_1e, …, T_me` are linearly
  independent in `𝕋e/2𝕋e`, i.e. `Σ λ_n T_n e ∈ 2𝕋e` (`λ_n ∈ ℤ`) implies that all `λ_n` are even -/
  wind_of : ∀ p m : ℕ, (∀ c : Fin m → ℤ, (∃ x ∈ D.TE p, ∑ n : Fin m, c n • D.Te p (n + 1) = 2 • x) →
    ∀ n, (2 : ℤ) ∣ c n) → W p m

/-! ## Reduction modulo `2` of integral rationals -/

/-- `q ∈ ℚ` is an integer -/
def IsZ (q : ℚ) : Prop := ∃ z : ℤ, q = z

/-- `q ↦ ⌊q⌋ mod 2` (the reduction modulo `2` on integers) -/
noncomputable def fl (q : ℚ) : ZMod 2 := ((⌊q⌋ : ℤ) : ZMod 2)

theorem fl_int (z : ℤ) : fl z = z := by simp [fl]

theorem IsZ.add {q r : ℚ} (hq : IsZ q) (hr : IsZ r) : IsZ (q + r) := by
  obtain ⟨a, rfl⟩ := hq; obtain ⟨b, rfl⟩ := hr; exact ⟨a + b, by push_cast; ring⟩

theorem IsZ.mul_int {q : ℚ} (hq : IsZ q) (k : ℤ) : IsZ (k * q) := by
  obtain ⟨a, rfl⟩ := hq; exact ⟨k * a, by push_cast; ring⟩

theorem fl_add {q r : ℚ} (hq : IsZ q) (hr : IsZ r) : fl (q + r) = fl q + fl r := by
  obtain ⟨a, rfl⟩ := hq; obtain ⟨b, rfl⟩ := hr
  rw [← Int.cast_add, fl_int, fl_int, fl_int]; push_cast; ring

theorem fl_mul_int {q : ℚ} (hq : IsZ q) (k : ℤ) : fl (k * q) = (k : ZMod 2) * fl q := by
  obtain ⟨a, rfl⟩ := hq
  rw [← Int.cast_mul, fl_int, fl_int]; push_cast; ring

theorem isZ_sum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (q : ι → ℚ) (hq : ∀ i ∈ s, IsZ (q i)) :
    IsZ (∑ i ∈ s, k i * q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hq i (Finset.mem_insert_self i s)).mul_int (k i)).add
      (ih fun j hj => hq j (Finset.mem_insert_of_mem hj))

theorem fl_sum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (q : ι → ℚ) (hq : ∀ i ∈ s, IsZ (q i)) :
    fl (∑ i ∈ s, k i * q i) = ∑ i ∈ s, (k i : ZMod 2) * fl (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fl]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsZ (q j) := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      fl_add ((hq i (Finset.mem_insert_self i s)).mul_int (k i)) (isZ_sum s k q hs),
      fl_mul_int (hq i (Finset.mem_insert_self i s)), ih hs]

/-! ## `lem:intersection` -/

/-- **The field `CorBoundInputs4.intersection`** (`Stage3/Final.lean`; Stage 2's
`CorBoundInputs.intersection`, `lem:intersection` for `ℓ = 2`), exactly its type, from
`IntersectionInputs W`. -/
theorem intersection_of {W : ℕ → ℕ → Prop} (I : IntersectionInputs W) :
    ∀ m M p : ℕ, 1 ≤ m → M.Prime → M ≠ 2 → m < M → p.Prime → 2 * m * M < p →
      ∀ u : ZMod M, (p : ZMod M) * u = 1 → EpsRankFull 2 M m u → W p m := by
  classical
  intro m M p hm hM hM2 hmM hp hpM u hu hrank
  have : NeZero M := ⟨hM.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; have := hM.two_le; nlinarith
  have hpM' : p ≠ M := by intro h; subst h; nlinarith
  set D := I.D with hD
  -- integrality of the relevant intersection numbers
  have hZop : ∀ x ∈ D.TE p, ∀ a : (ZMod M)ˣ, IsZ (D.ip p M a (D.op p x)) := fun x hx a =>
    I.ip_int p M hp hM hpM' a _ (I.op_int p hp x hx)
  have hZT : ∀ b, 1 ≤ b → ∀ a : (ZMod M)ˣ, IsZ (D.ip p M a (D.op p (D.Te p b))) := fun b hb a =>
    hZop _ (I.T_mem p b hb) a
  have hZL : ∀ n, 1 ≤ n → n ≤ m → ∀ a : (ZMod M)ˣ, IsZ (D.ip p M a (D.Le p n)) := by
    intro n hn1 hn2 a
    rcases I.dkss67 m M p hm hM hM2 hmM hp hpM u hu n hn1 hn2 a with h | h
    · exact ⟨_, h⟩
    · exact ⟨-epsEntry M u n a, by rw [h]; push_cast; ring⟩
  -- the images in `F = 𝔽₂^{(ℤ/M)^×}`
  let R : Fin m → ((ZMod M)ˣ → ZMod 2) := fun j a => fl (D.ip p M a (D.op p (D.Te p (j + 1))))
  let row : Fin m → ((ZMod M)ˣ → ZMod 2) := fun n a => ((epsEntry M u (n.val + 1) a : ℤ) : ZMod 2)
  let S := Submodule.span (ZMod 2) (Set.range R)
  have hRmem : ∀ b, 1 ≤ b → b ≤ m → (fun a => fl (D.ip p M a (D.op p (D.Te p b)))) ∈ S := by
    intro b hb1 hb2
    have : (fun a => fl (D.ip p M a (D.op p (D.Te p b)))) = R ⟨b - 1, by omega⟩ := by
      simp only [R, Nat.sub_add_cancel hb1]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  -- `(T₂ - 3)T'_n e` maps into `S`
  have hTpe : ∀ n, 1 ≤ n → n ≤ m → (fun a => fl (D.ip p M a (D.op p (D.Tpe p n)))) ∈ S := by
    intro n hn1 hn2
    have hdiv : ∀ x ∈ n.divisorsAntidiagonal, 1 ≤ x.2 ∧ x.2 ≤ m := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have h2 : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact hx.1.symm⟩
      exact ⟨Nat.pos_of_dvd_of_pos h2 (by omega), le_trans (Nat.le_of_dvd (by omega) h2) hn2⟩
    have heq : (fun a => fl (D.ip p M a (D.op p (D.Tpe p n)))) =
        ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ZMod 2) •
          (fun a => fl (D.ip p M a (D.op p (D.Te p x.2)))) := by
      funext a
      simp only [IntersectionData.Tpe, map_sum, map_zsmul, smul_eq_mul, Finset.sum_apply,
        Pi.smul_apply]
      simp only [zsmul_eq_mul]
      rw [fl_sum _ _ _ fun x hx => hZT x.2 (hdiv x hx).1 a]
    rw [heq]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (hRmem x.2 (hdiv x hx).1 (hdiv x hx).2)
  -- `L_n e` maps into `S`, by induction (`L_n e = (T₂ - 3)T'_n e + [2 ∣ n] L_{n/2} e`)
  have hL : ∀ n, 1 ≤ n → n ≤ m → (fun a => fl (D.ip p M a (D.Le p n))) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 hn2
      have hrel := I.rel p hp hp2 n hn1
      by_cases hev : Even n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hev)] at hrel
        have hn2' : 1 ≤ n / 2 := by obtain ⟨k, hk⟩ := hev; omega
        have hlt : n / 2 < n := by omega
        have heq : (fun a => fl (D.ip p M a (D.Le p n))) =
            (fun a => fl (D.ip p M a (D.op p (D.Tpe p n)))) +
              (fun a => fl (D.ip p M a (D.Le p (n / 2)))) := by
          funext a
          have : D.Le p n = D.op p (D.Tpe p n) + D.Le p (n / 2) := by rw [hrel]; abel
          rw [Pi.add_apply, this, map_add]
          apply fl_add
          · have h' : D.op p (D.Tpe p n) = D.Le p n - D.Le p (n / 2) := hrel
            rw [h', map_sub, sub_eq_add_neg]
            refine (hZL n hn1 hn2 a).add ?_
            obtain ⟨z, hz⟩ := hZL (n / 2) hn2' (by omega) a
            exact ⟨-z, by rw [hz]; push_cast; ring⟩
          · exact hZL (n / 2) hn2' (by omega) a
        rw [heq]
        exact S.add_mem (hTpe n hn1 hn2) (ih (n / 2) hlt hn2' (by omega))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hev), sub_zero] at hrel
        have heq : (fun a => fl (D.ip p M a (D.Le p n))) =
            (fun a => fl (D.ip p M a (D.op p (D.Tpe p n)))) := by
          funext a; rw [hrel]
        rw [heq]; exact hTpe n hn1 hn2
  -- the rows of the `ε`-matrix lie in `S`
  have hrow : ∀ j, row j ∈ S := by
    intro j
    have : row j = fun a => fl (D.ip p M a (D.Le p (j + 1))) := by
      funext a
      rcases I.dkss67 m M p hm hM hM2 hmM hp hpM u hu (j + 1) (by omega) (by omega) a with h | h
      · rw [h, fl_int]
      · rw [h, ← Int.cast_neg, fl_int]; push_cast
        rw [ZMod.neg_eq_self_mod_two]
    rw [this]; exact hL (j + 1) (by omega) (by omega)
  -- so the `R j` are linearly independent (dimension count)
  have hli : LinearIndependent (ZMod 2) R := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    apply le_antisymm
    · rw [← finrank_span_eq_card hrank]
      exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hrow j))
    · exact finrank_range_le_card R
  -- the final step
  apply I.wind_of p m
  rintro c ⟨x, hx, hsum⟩ n
  rw [Fintype.linearIndependent_iff] at hli
  have h0 : ∑ j, ((c j : ℤ) : ZMod 2) • R j = 0 := by
    funext a
    have h1 : ∑ j : Fin m, (c j : ℚ) * D.ip p M a (D.op p (D.Te p (j + 1))) =
        2 * D.ip p M a (D.op p x) := by
      have h := congrArg (fun v => D.ip p M a (D.op p v)) hsum
      simp only [map_sum, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul] at h
      exact_mod_cast h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, R]
    rw [← fl_sum Finset.univ c (fun j : Fin m => D.ip p M a (D.op p (D.Te p (j + 1))))
      (fun j _ => hZT (j + 1) (by omega) a), h1]
    obtain ⟨z, hz⟩ := hZop x hx a
    rw [hz, show (2 : ℚ) * (z : ℚ) = ((2 * z : ℤ) : ℚ) by push_cast; ring, fl_int]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have := hli _ h0 n
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c n) 2).mp this

end Paper57.Stage3.Narrow.Intersection
