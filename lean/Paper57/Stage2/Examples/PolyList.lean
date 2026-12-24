import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.List.GetD

set_option linter.unusedSectionVars false

/-!
# Paper 57, Stage 2 (track B): polynomial arithmetic on coefficient lists

Computable arithmetic on coefficient lists (lowest degree first) over a commutative ring `C` with
decidable equality, and its evaluation `evalL φ α l = ∑ φ(lᵢ) αⁱ` in any commutative ring `R`.
Every operation is proved to commute with `evalL`; the reduction `remL f d` (remainder modulo a
polynomial `f`) is correct *by construction*: it is `d - q * f` for a quotient `q` computed by long
division, and its correctness (`evalL_remL`) does not depend on the quotient being right.

These lists are what the kernel computes with (`decide +kernel`); `ofList` turns a list into a
mathlib polynomial, and `eval₂_ofList` connects the two.
-/

namespace Paper57.Stage2.Examples

open Polynomial

section Arith

variable {C : Type*} [CommRing C] [DecidableEq C]

/-- Sum of coefficient lists. -/
def addL : List C → List C → List C
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

/-- Scalar multiple. -/
def smulL (c : C) : List C → List C
  | [] => []
  | a :: as => (c * a) :: smulL c as

/-- Negation. -/
def negL : List C → List C
  | [] => []
  | a :: as => (-a) :: negL as

/-- Difference. -/
def subL (a b : List C) : List C := addL a (negL b)

/-- Product (schoolbook). -/
def mulL : List C → List C → List C
  | [], _ => []
  | a :: as, l => addL (smulL a l) (0 :: mulL as l)

/-- `c + X * t`, dropping a zero constant if `t` is empty. -/
def consTrim (c : C) : List C → List C
  | [] => if c = 0 then [] else [c]
  | a :: as => c :: a :: as

/-- Remove trailing zero coefficients. -/
def trimL : List C → List C
  | [] => []
  | c :: cs => consTrim c (trimL cs)

/-- `l - c * g`, with `g` aligned at the head of `l` (used on reversed lists). -/
def subMulPrefix (c : C) : List C → List C → List C
  | l, [] => l
  | [], g :: gs => (-(c * g)) :: subMulPrefix c [] gs
  | a :: as, g :: gs => (a - c * g) :: subMulPrefix c as gs

/-- Long division on reversed lists by the reversed monic polynomial `1 :: frest`; returns the
reversed quotient (with `k` coefficients). -/
def quotRevAux (frest : List C) : ℕ → List C → List C
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, c :: rest => c :: quotRevAux frest k (subMulPrefix c rest frest)

/-- A quotient of `d` by `f` (the true quotient when `f` is monic; correctness of `remL` does not
depend on it). -/
def quotL (f d : List C) : List C :=
  (quotRevAux f.reverse.tail (d.length + 1 - f.length) d.reverse).reverse

/-- The remainder `d - quotL f d * f`, trimmed. -/
def remL (f d : List C) : List C := trimL (subL d (mulL (quotL f d) f))

/-- Product modulo `f`. -/
def mulModL (f a b : List C) : List C := remL f (mulL a b)

/-- The value of a list of bits (least significant first). -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- One square-and-multiply step: `r ^ 2 * h ^ b` modulo `f`. -/
def sqMulStep (f h : List C) (b : Bool) (r : List C) : List C :=
  if b then mulModL f (mulModL f r r) h else mulModL f r r

/-- `h ^ bitsVal bs` modulo `f`, by square and multiply. -/
def powBits (f h : List C) : List Bool → List C
  | [] => [1]
  | b :: bs => sqMulStep f h b (powBits f h bs)

end Arith

section Eval

variable {C : Type*} [CommRing C] [DecidableEq C] {R : Type*} [CommRing R]

/-- Evaluation of a coefficient list at `α`, via the ring hom `φ`. -/
def evalL (φ : C →+* R) (α : R) : List C → R
  | [] => 0
  | c :: cs => φ c + α * evalL φ α cs

variable (φ : C →+* R) (α : R)

@[simp] lemma evalL_nil : evalL φ α [] = 0 := rfl

@[simp] lemma evalL_cons (c : C) (cs : List C) :
    evalL φ α (c :: cs) = φ c + α * evalL φ α cs := rfl

lemma evalL_addL : ∀ a b : List C, evalL φ α (addL a b) = evalL φ α a + evalL φ α b
  | [], l => by simp [addL]
  | a :: as, [] => by simp [addL]
  | a :: as, b :: bs => by
    simp only [addL, evalL_cons, map_add, evalL_addL as bs]; ring

lemma evalL_smulL (c : C) : ∀ l : List C, evalL φ α (smulL c l) = φ c * evalL φ α l
  | [] => by simp [smulL]
  | a :: as => by simp only [smulL, evalL_cons, map_mul, evalL_smulL c as]; ring

lemma evalL_negL : ∀ l : List C, evalL φ α (negL l) = -evalL φ α l
  | [] => by simp [negL]
  | a :: as => by simp only [negL, evalL_cons, map_neg, evalL_negL as]; ring

lemma evalL_subL (a b : List C) : evalL φ α (subL a b) = evalL φ α a - evalL φ α b := by
  simp only [subL, evalL_addL, evalL_negL]; ring

lemma evalL_mulL : ∀ a b : List C, evalL φ α (mulL a b) = evalL φ α a * evalL φ α b
  | [], l => by simp [mulL]
  | a :: as, l => by
    simp only [mulL, evalL_addL, evalL_smulL, evalL_cons, map_zero, evalL_mulL as l]; ring

lemma evalL_consTrim (c : C) : ∀ t : List C, evalL φ α (consTrim c t) = φ c + α * evalL φ α t
  | [] => by
    by_cases h : c = 0
    · simp [consTrim, h]
    · simp [consTrim, h]
  | a :: as => rfl

lemma evalL_trimL : ∀ l : List C, evalL φ α (trimL l) = evalL φ α l
  | [] => rfl
  | c :: cs => by simp only [trimL, evalL_consTrim, evalL_trimL cs, evalL_cons]

variable {φ α}

lemma evalL_remL {f : List C} (hf : evalL φ α f = 0) (d : List C) :
    evalL φ α (remL f d) = evalL φ α d := by
  simp [remL, evalL_trimL, evalL_subL, evalL_mulL, hf]

lemma evalL_mulModL {f : List C} (hf : evalL φ α f = 0) (a b : List C) :
    evalL φ α (mulModL f a b) = evalL φ α a * evalL φ α b := by
  simp [mulModL, evalL_remL hf, evalL_mulL]

lemma evalL_powBits {f : List C} (hf : evalL φ α f = 0) (h : List C) :
    ∀ bs : List Bool, evalL φ α (powBits f h bs) = evalL φ α h ^ bitsVal bs
  | [] => by simp [powBits, bitsVal]
  | b :: bs => by
    cases b
    · simp only [powBits, sqMulStep, Bool.false_eq_true, ↓reduceIte, evalL_mulModL hf,
        evalL_powBits hf h bs, bitsVal]
      ring
    · simp only [powBits, sqMulStep, ↓reduceIte, evalL_mulModL hf, evalL_powBits hf h bs, bitsVal]
      ring

/-- An identity check: if `remL f (subL a b) = []` then `a` and `b` have the same value at a root
of `f`. -/
lemma evalL_eq_of_remL {f : List C} (hf : evalL φ α f = 0) {a b : List C}
    (h : remL f (subL a b) = []) : evalL φ α a = evalL φ α b := by
  have := evalL_remL hf (subL a b)
  rw [h, evalL_nil, evalL_subL] at this
  exact (sub_eq_zero.mp this.symm)

end Eval

section OfList

variable {C : Type*} [CommRing C]

/-- The polynomial with coefficient list `l` (lowest degree first). -/
noncomputable def ofList : List C → C[X]
  | [] => 0
  | c :: cs => Polynomial.C c + X * ofList cs

lemma eval₂_ofList [DecidableEq C] {R : Type*} [CommRing R] (φ : C →+* R) (α : R) :
    ∀ l : List C, (ofList l).eval₂ φ α = evalL φ α l
  | [] => by simp [ofList]
  | c :: cs => by simp [ofList, eval₂_ofList φ α cs]

lemma map_ofList {D : Type*} [CommRing D] (φ : C →+* D) :
    ∀ l : List C, (ofList l).map φ = ofList (l.map φ)
  | [] => by simp [ofList]
  | c :: cs => by simp [ofList, map_ofList φ cs]

lemma coeff_ofList : ∀ (l : List C) (i : ℕ), (ofList l).coeff i = l.getD i 0
  | [], i => by simp [ofList]
  | c :: cs, 0 => by simp [ofList]
  | c :: cs, i + 1 => by simp [ofList, coeff_ofList cs i]

lemma natDegree_ofList_le (l : List C) : (ofList l).natDegree ≤ l.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_ofList]
  exact List.getD_eq_default _ _ (by omega)

/-- A list whose coefficient at `n = length - 1` is `1` gives a monic polynomial of degree `n`. -/
lemma natDegree_ofList_of_getD [Nontrivial C] (l : List C) (n : ℕ) (hn : l.length = n + 1)
    (h1 : l.getD n 0 = 1) : (ofList l).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_ofList_le l; omega
  · rw [coeff_ofList, h1]; exact one_ne_zero

lemma monic_ofList_of_getD [Nontrivial C] (l : List C) (n : ℕ) (hn : l.length = n + 1)
    (h1 : l.getD n 0 = 1) : (ofList l).Monic := by
  rw [Monic, leadingCoeff, natDegree_ofList_of_getD l n hn h1, coeff_ofList, h1]

end OfList

end Paper57.Stage2.Examples
