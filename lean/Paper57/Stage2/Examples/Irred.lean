import Paper57.Stage2.Examples.PolyList
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Paper 57, Stage 2 (track B): irreducibility certificates

A monic `f ∈ ℤ[X]` of degree `n` is irreducible over `ℚ` if its reduction modulo a prime `ℓ` is
irreducible over `𝔽_ℓ`, and the latter is checked with mathlib's Rabin test
`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`:
`f ∣ X^(ℓ^n) - X`, and `f` is coprime to `X^(ℓ^m) - X` for every proper divisor `m` of `n`.

The certificate: the list `hs` of the residues `X^(ℓ^i) mod (f, ℓ)` for `i = 0, …, n`, each the
`ℓ`-th power of the previous one (checked by square and multiply, `powBitsP`), with `hs[n] = X`;
and for each proper divisor `m` an inverse `v` of `X^(ℓ^m) - X` modulo `(f, ℓ)`. All the
arithmetic is on integer lists, reduced modulo `ℓ` (`modCoeffs`), and evaluated in
`AdjoinRoot (f mod ℓ)` through `Int.castRingHom`; it is checked by `decide +kernel`.
-/

set_option linter.unusedSectionVars false

namespace Paper57.Stage2.Examples

open Polynomial

/-! ## Arithmetic modulo `ℓ` on integer lists -/

/-- Reduce every coefficient modulo `ℓ`. -/
def modCoeffs (ℓ : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (a % ℓ) :: modCoeffs ℓ as

/-- Product modulo `(f, ℓ)`. -/
def mulModP (f : List ℤ) (ℓ : ℤ) (a b : List ℤ) : List ℤ :=
  trimL (modCoeffs ℓ (remL f (mulL a b)))

/-- One square-and-multiply step modulo `(f, ℓ)`. -/
def sqMulStepP (f : List ℤ) (ℓ : ℤ) (h : List ℤ) (b : Bool) (r : List ℤ) : List ℤ :=
  if b then mulModP f ℓ (mulModP f ℓ r r) h else mulModP f ℓ r r

/-- `h ^ bitsVal bs` modulo `(f, ℓ)`. -/
def powBitsP (f : List ℤ) (ℓ : ℤ) (h : List ℤ) : List Bool → List ℤ
  | [] => [1]
  | b :: bs => sqMulStepP f ℓ h b (powBitsP f ℓ h bs)

/-- Each entry is the previous one to the power `bitsVal bits`, modulo `(f, ℓ)`. -/
def frobChainOK (f : List ℤ) (ℓ : ℤ) (bits : List Bool) : List (List ℤ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (powBitsP f ℓ a bits == b) && frobChainOK f ℓ bits (b :: rest)

/-- `v * (h - X) ≡ 1` modulo `(f, ℓ)`. -/
def coprimeOK (f : List ℤ) (ℓ : ℤ) (h v : List ℤ) : Bool :=
  trimL (modCoeffs ℓ (remL f (subL (mulL v (subL h [0, 1])) [1]))) == []

section Eval

variable {R : Type*} [CommRing R] {ψ : ℤ →+* R} {α : R}

lemma evalL_modCoeffs {ℓ : ℤ} (hℓ : ψ ℓ = 0) :
    ∀ l : List ℤ, evalL ψ α (modCoeffs ℓ l) = evalL ψ α l
  | [] => rfl
  | a :: as => by
    have : ψ (a % ℓ) = ψ a := by
      rw [Int.emod_def, map_sub, map_mul, hℓ, zero_mul, sub_zero]
    simp only [modCoeffs, evalL_cons, this, evalL_modCoeffs hℓ as]

lemma evalL_mulModP {f : List ℤ} {ℓ : ℤ} (hf : evalL ψ α f = 0) (hℓ : ψ ℓ = 0) (a b : List ℤ) :
    evalL ψ α (mulModP f ℓ a b) = evalL ψ α a * evalL ψ α b := by
  simp [mulModP, evalL_trimL, evalL_modCoeffs hℓ, evalL_remL hf, evalL_mulL]

lemma evalL_powBitsP {f : List ℤ} {ℓ : ℤ} (hf : evalL ψ α f = 0) (hℓ : ψ ℓ = 0) (h : List ℤ) :
    ∀ bs : List Bool, evalL ψ α (powBitsP f ℓ h bs) = evalL ψ α h ^ bitsVal bs
  | [] => by simp [powBitsP, bitsVal]
  | b :: bs => by
    cases b
    · simp only [powBitsP, sqMulStepP, Bool.false_eq_true, ↓reduceIte, evalL_mulModP hf hℓ,
        evalL_powBitsP hf hℓ h bs, bitsVal]
      ring
    · simp only [powBitsP, sqMulStepP, ↓reduceIte, evalL_mulModP hf hℓ, evalL_powBitsP hf hℓ h bs,
        bitsVal]
      ring

lemma frobChain_eval {f : List ℤ} {ℓ : ℤ} (hf : evalL ψ α f = 0) (hℓ : ψ ℓ = 0) {bits : List Bool}
    (q : ℕ) (hq : bitsVal bits = q) :
    ∀ (hs : List (List ℤ)) (a : List ℤ) (k : ℕ), frobChainOK f ℓ bits (a :: hs) = true →
      evalL ψ α a = α ^ (q ^ k) →
      ∀ i, i < hs.length + 1 → evalL ψ α ((a :: hs).getD i []) = α ^ (q ^ (k + i))
  | [], a, k, _, ha, i, hi => by
    have : i = 0 := by simp at hi; omega
    subst this; simpa using ha
  | b :: rest, a, k, hc, ha, i, hi => by
    simp only [frobChainOK, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hab, hc⟩ := hc
    rcases i with _ | i
    · simpa using ha
    · have hb : evalL ψ α b = α ^ (q ^ (k + 1)) := by
        rw [← hab, evalL_powBitsP hf hℓ, ha, hq, ← pow_mul, pow_succ]
      have := frobChain_eval hf hℓ q hq rest b (k + 1) hc hb i (by simp at hi ⊢; omega)
      simp only [List.getD_cons_succ]
      rw [this]; congr 2; omega

end Eval

/-! ## The irreducibility theorem -/

/-- Irreducibility of `f mod ℓ` from a Rabin certificate. -/
theorem irreducible_mod_of_cert (ℓ : ℕ) [hℓp : Fact ℓ.Prime] (fZ : List ℤ) (n : ℕ)
    (hlen : fZ.length = n + 1) (hlead : fZ.getD n 0 = 1) (hn : 0 < n)
    (fr : List ℤ) (hfr : modCoeffs ℓ fZ = fr)
    (bits : List Bool) (hbits : bitsVal bits = ℓ)
    (hs : List (List ℤ)) (hlen2 : hs.length = n + 1) (hhead : hs.getD 0 [] = [0, 1])
    (hchain : frobChainOK fr ℓ bits hs = true) (hlast : hs.getD n [] = [0, 1])
    (certs : List (ℕ × List ℤ))
    (hcerts : certs.all (fun c => coprimeOK fr ℓ (hs.getD c.1 []) c.2) = true)
    (hcover : ∀ m ∈ List.range n, m ∣ n → m ∈ certs.map Prod.fst) :
    Irreducible ((ofList fZ).map (Int.castRingHom (ZMod ℓ))) := by
  set fp := (ofList fZ).map (Int.castRingHom (ZMod ℓ)) with hfp
  have hmon : (ofList fZ).Monic := monic_ofList_of_getD fZ n hlen hlead
  have hdeg : fp.natDegree = n := by
    rw [hfp, hmon.natDegree_map, natDegree_ofList_of_getD fZ n hlen hlead]
  -- the ring `R = 𝔽_ℓ[X]/(fp)` and the evaluation `ψ : ℤ → R`
  let ψ : ℤ →+* AdjoinRoot fp := (AdjoinRoot.of fp).comp (Int.castRingHom (ZMod ℓ))
  let α := AdjoinRoot.root fp
  have hmk : ∀ l : List ℤ, AdjoinRoot.mk fp ((ofList l).map (Int.castRingHom (ZMod ℓ))) =
      evalL ψ α l := by
    intro l
    rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_map, AdjoinRoot.algebraMap_eq, eval₂_ofList]
  have hfZ : evalL ψ α fZ = 0 := by
    rw [← hmk, AdjoinRoot.mk_self]
  have hℓ : ψ (ℓ : ℤ) = 0 := by
    show AdjoinRoot.of fp ((ℓ : ℤ) : ZMod ℓ) = 0
    rw [Int.cast_natCast, ZMod.natCast_self, map_zero]
  have hfr' : evalL ψ α fr = 0 := by rw [← hfr, evalL_modCoeffs hℓ, hfZ]
  have hh0 : evalL ψ α (hs.getD 0 []) = α ^ (ℓ ^ 0) := by
    rw [hhead]; simp [α]
  have hpow : ∀ i, i ≤ n → evalL ψ α (hs.getD i []) = α ^ (ℓ ^ i) := by
    intro i hi
    obtain ⟨a, rest, hrest⟩ : ∃ a rest, hs = a :: rest := by
      cases hs with
      | nil => simp at hlen2
      | cons a rest => exact ⟨a, rest, rfl⟩
    subst hrest
    have ha : evalL ψ α a = α ^ (ℓ ^ 0) := by simpa using hh0
    have := frobChain_eval hfr' (by exact_mod_cast hℓ) ℓ hbits rest a 0 hchain ha i
      (by simp at hlen2 ⊢; omega)
    simpa using this
  have hX : evalL ψ α [0, 1] = α := by simp
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by omega), Nat.card_zmod, hdeg]
  refine ⟨?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, ← hpow n le_rfl, hlast, hX,
      sub_self]
  · intro m hm hmn
    have hmle : m ≤ n := Nat.le_of_dvd hn hm
    obtain ⟨⟨m', v⟩, hmem, rfl⟩ :=
      List.mem_map.mp (hcover m (List.mem_range.mpr (lt_of_le_of_ne hmle hmn)) hm)
    have hc := List.all_eq_true.mp hcerts _ hmem
    simp only [coprimeOK, beq_iff_eq] at hc
    have hev := congrArg (evalL ψ α) hc
    rw [evalL_trimL, evalL_modCoeffs (by exact_mod_cast hℓ), evalL_remL hfr', evalL_subL,
      evalL_mulL, evalL_subL, hpow m' hmle, hX, evalL_nil] at hev
    have hev' : evalL ψ α [1] = 1 := by simp
    rw [hev', sub_eq_zero] at hev
    set vp := (ofList v).map (Int.castRingHom (ZMod ℓ))
    have hdvd : fp ∣ vp * (X ^ ℓ ^ m' - X) - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one,
        hmk, hev, sub_self]
    obtain ⟨w, hw⟩ := hdvd
    exact ⟨-w, vp, by linear_combination hw⟩

/-- Irreducibility over `ℚ` of a monic integer polynomial whose reduction modulo `ℓ` is
irreducible. -/
theorem irreducible_rat_of_mod (ℓ : ℕ) [Fact ℓ.Prime] (fZ : List ℤ) (n : ℕ)
    (hlen : fZ.length = n + 1) (hlead : fZ.getD n 0 = 1)
    (h : Irreducible ((ofList fZ).map (Int.castRingHom (ZMod ℓ)))) (fQ : List ℚ)
    (hfQ : fZ.map (Int.cast : ℤ → ℚ) = fQ) : Irreducible (ofList fQ) := by
  have hmon : (ofList fZ).Monic := monic_ofList_of_getD fZ n hlen hlead
  have hZ : Irreducible (ofList fZ) :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod ℓ)) (ofList fZ) hmon h
  have := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hZ
  rw [map_ofList] at this
  rw [← hfQ]
  convert this using 2

end Paper57.Stage2.Examples
