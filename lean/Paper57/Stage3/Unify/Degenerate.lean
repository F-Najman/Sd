import Paper57.Stage3.Unify.FIRel

/-!
# Paper 57, Stage 3, track A: explicit degenerate models of the formal-immersion inputs

Review `review/2026-12-23-stage2-A4-adversarial.md`, S7: `lem:fi` b) (`LemFIb`, here `LemFIbAt`) and
the records (`FICusps`, `FI37`, `FI43`, `FI53L7`, `FI61`) are coupled only through the abstract
predicate `FormalImm`, so the split of the content between the (E/O) input and the (F) records rests
on the docstring of `FormalImm`. The models below (adapted from the review's scratch file
`review/stage2-scratch-A4/T.lean`, with `H` trivial at every key) make this explicit:

* `FDtriv fi` (`X_H = X₁(p)`, `π = id`, `FormalImm := fi`): `FILink` (so `FILinkAt` at every key),
  every `Premise` and `FIMono` hold;
* with `fi = True` all the records hold (`records_triv`), and `lem:fi` b) at a key becomes the
  injectivity of reduction on effective divisors of `X₁(p)` (`lemFIbAt_true_iff`), false for the
  actual curves (for `d ≥ gon_ℚ X₁(p)` there are infinitely many effective divisors of degree `d`
  over `ℚ` and finitely many over `𝔽₂`);
* with `fi = False` `lem:fi` b) holds (`fib_false`) and the records fail as soon as a sum of rational
  cusps of the right degree exists;
* `FDself` (`FormalImm x̄ :=` "at most one effective divisor reduces to `x̄`"): `lem:fi` b) holds by
  definition (`fib_self`) and the records carry all the content.
-/

namespace Paper57.Stage3.Unify

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI Paper57.Stage2.Rel

section Deg

variable (X : X1Model) (F : F2Model) (R : RedModel X F)

/-- The model with `H` trivial at every key and `FormalImm := fi`. -/
def FDtriv (fi : Prop) : FIData X F where
  Cl := fun p _ => X.Cl p
  IsCusp := fun {p _} x => X.IsCusp x
  Pt := fun p _ => F.Pt p
  red := fun {p _} x => R.red x
  push := fun {p _} x => {x}
  pushF := fun {p _} y => {y}
  FormalImm := fun _ _ _ => fi
  Pic := fun _ _ => PUnit
  pdeg := fun _ _ => 0
  Tgt := fun _ _ => PUnit
  t := fun _ _ => 0
  TgtF := fun _ _ => PUnit
  redT := fun _ _ => 0

theorem link_triv (fi : Prop) : FILink (FDtriv X F R fi) R where
  red_push := by
    intro p _ _ k x
    show (({x} : Multiset (X.Cl p)).bind R.red) = (R.red x).bind fun y => ({y} : Multiset (F.Pt p))
    rw [Multiset.singleton_bind, Multiset.bind_singleton, Multiset.map_id']
  push_ne := by intro p _ _ k x; exact Multiset.singleton_ne_zero x
  push_cusp := by
    intro p _ _ k x hx z hz
    have : z = x := Multiset.mem_singleton.mp hz
    subst this; exact hx
  push_noncusp := by
    intro p _ _ k x hx z hz
    have : z = x := Multiset.mem_singleton.mp hz
    subst this; exact hx

theorem premise_triv (fi : Prop) (p k : ℕ) : (FDtriv X F R fi).Premise p k := by
  haveI : Subsingleton ((FDtriv X F R fi).Tgt p k) := (inferInstance : Subsingleton PUnit)
  exact ⟨Set.subsingleton_of_subsingleton.finite, fun a _ b _ _ => Subsingleton.elim _ _⟩

theorem mono_triv (fi : Prop) (p k : ℕ) : FIMonoAt (FDtriv X F R fi) p k :=
  fun _ _ h _ => h

/-- With `FormalImm := True` all the formal-immersion records hold. -/
theorem records_triv (E : ExcSets F) (orb : Bool → Multiset (F.Pt 53)) :
    FICusps (FDtriv X F R True) ∧ FI37 (FDtriv X F R True) E ∧ FI43 (FDtriv X F R True) E ∧
      FI53L7 (FDtriv X F R True) orb ∧ FI61 (FDtriv X F R True) :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- With `FormalImm := True`, `lem:fi` b) at a key is the injectivity of reduction on effective
divisors of `X₁(p)`. -/
theorem lemFIbAt_true_iff (p k : ℕ) :
    LemFIbAt (FDtriv X F R True) p k ↔
      ∀ D₁ D₂ : Multiset (X.Cl p), D₁.bind R.red = D₂.bind R.red → D₁ = D₂ := by
  constructor
  · intro fib D₁ D₂ h
    exact fib (premise_triv X F R True p k) _ trivial D₁ D₂ rfl h.symm
  · intro h _ xbar _ D₁ D₂ h1 h2
    exact h D₁ D₂ (h1.trans h2.symm)

/-- With `FormalImm := False`, `lem:fi` b) holds at every key. -/
theorem fib_false (p k : ℕ) : LemFIbAt (FDtriv X F R False) p k :=
  fun _ _ h => h.elim

/-- With `FormalImm := False`, the record at `(22, 61)` fails as soon as there is a sum of
`𝔽₂`-rational cusps of degree `22`. -/
theorem fi61_false (xbar : Multiset (F.Pt 61)) (hrat : ∀ c ∈ xbar, F.kind c = FKind.ratCusp)
    (hdeg : F.divDeg xbar = 22) : ¬ FI61 (FDtriv X F R False) :=
  fun rec => rec xbar hrat hdeg

/-- The self-fulfilling `FormalImm`: at most one effective divisor reduces to `x̄`. -/
def FDself : FIData X F :=
  { FDtriv X F R True with
    FormalImm := fun p _ xbar => ∀ D₁ D₂ : Multiset (X.Cl p),
      D₁.bind R.red = xbar → D₂.bind R.red = xbar → D₁ = D₂ }

/-- With the self-fulfilling `FormalImm`, `lem:fi` b) holds at every key by definition. -/
theorem fib_self (p k : ℕ) : LemFIbAt (FDself X F R) p k :=
  fun _ _ h D₁ D₂ h1 h2 => h D₁ D₂ h1 h2

end Deg

end Paper57.Stage3.Unify
