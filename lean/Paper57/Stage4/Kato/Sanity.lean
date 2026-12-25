import Paper57.Stage4.Kato.Model
import Paper57.Stage3.Leaves.Sanity

/-!
# Paper 57, Stage 4, track K: a toy instance of `KatoCore4` (consistency of the structure alone)

A toy, not a model of the modular curves: `Pic p = ℤ × ℤ/r(p)` (degree, and a "Mordell–Weil" part
`J = 0 × ℤ/r(p)`), with `r(p) = 2` at `p ∈ {41, 47, 59, 71}` and `r(p) = 0` (so `ℤ`, positive rank)
elsewhere; the diamond operators act trivially; no strange characters. Two orbits per level, both
with trivial character: `true` with `A_f(ℚ) = ℤ/r(p)` and `L(f, 1) = 0` iff `r(p) = 0`, and `false`
with `A_f(ℚ) = ℤ/2` and `L(f, 1) ≠ 0`. All the fields of `KatoModel` and the record `J1_rec` hold, and
`Lzero` is non-vacuous (`J₁(p)(ℚ)` is infinite at the other primes), so `lemFiniteGen_of` and
`J1_finite_of` are applied to a structure where `kato`, `decomp` and `dia_proj` all matter.
The toy has no strange characters, so it does not satisfy the core's `strange_orders`.
-/

namespace Paper57.Stage4.Kato.Sanity

open Paper57 Paper57.Stage2 Paper57.Stage2.Global

/-- The rank levels: `ℤ/2` at the four rank-zero primes, `ℤ = ℤ/0` elsewhere. -/
def r (p : ℕ) : ℕ := if p ∈ ([41, 47, 59, 71] : List ℕ) then 2 else 0

/-- One closed point per level (track F's toy `Leaves.Sanity.yX`, so that the toy `Y73Data` of
`Leaves.Sanity` can be reused in `SanityJoint.lean`; the closed points do not enter `KatoModel`). -/
abbrev kX : X1Model := Paper57.Stage3.Leaves.Sanity.yX

/-- `Pic p = ℤ × ℤ/r(p)`, degree the first coordinate, trivial diamond operators. -/
abbrev kP : X1Pic kX where
  Pic p := ℤ × ZMod (r p)
  cls _ := (1, 0)
  pdeg _ := AddMonoidHom.fst ℤ _
  T2 x := {x, x, x}
  T2P _ := AddMonoidHom.id _
  diaP _ _ := AddMonoidHom.id _
  c0 _ := ()

/-- `A_f(ℚ)`: `ℤ/r(p)` for the orbit `true`, `ℤ/2` for `false`. -/
abbrev kMW (p : ℕ) : Bool → Type
  | true => ZMod (r p)
  | false => ZMod 2

instance (p : ℕ) (f : Bool) : AddCommGroup (kMW p f) := by
  cases f <;> exact inferInstanceAs (AddCommGroup (ZMod _))

/-- The projections: the second coordinate for `true`, `0` for `false`. -/
def kProj (p : ℕ) : (f : Bool) → kP.Pic p →+ kMW p f
  | true => AddMonoidHom.snd ℤ (ZMod (r p))
  | false => 0

/-- The newform data of the toy. -/
noncomputable abbrev kN : NewformData kP where
  Orb _ := Bool
  chi _ := 1
  Lzero {p} f := f = true ∧ r p = 0
  MW {p} f := kMW p f
  proj {p} f := kProj p f

/-- `α = ∑ c_a ⟨a⟩` acts as `∑ c_a` (trivial diamond operators). -/
theorem act_eq (p : ℕ) (α : ℕ →₀ ℤ) (c : kP.Pic p) :
    kP.act p α c = (α.sum fun _ n => n) • c := by
  unfold X1Pic.act
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  rfl

theorem r_ne_zero {p : ℕ} (h : r p ≠ 0) : r p = 2 := by
  unfold r at *
  split_ifs at * <;> simp_all

/-- **All the fields of `KatoModel`** hold in the toy (with no strange characters). -/
theorem kModel : KatoModel kP (fun _ _ => False) kN where
  orb_finite _ _ _ := inferInstanceAs (Finite Bool)
  kato p _ _ f hf := by
    cases f
    · exact inferInstanceAs (Finite (ZMod 2))
    · have h2 : r p = 2 := r_ne_zero fun h0 => hf ⟨rfl, h0⟩
      change Finite (ZMod (r p))
      rw [h2]
      infer_instance
  decomp p _ _ := by
    refine (Set.finite_singleton (0 : kP.Pic p)).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hf⟩
    have hb : b = 0 := hf true
    have ha' : a = 0 := ha
    simp [ha', hb]
  dia_J _ _ _ _ _ _ hc := hc
  dia_proj p hp _ f α hsupp hchar c _ := by
    have : Fact p.Prime := ⟨hp⟩
    have hsum : (α.sum fun _ n => n) = 0 := by
      have h := charEval_one (p := p) α hsupp
      rw [show kN.chi f = (1 : DirichletCharacter ℂ p) from rfl] at hchar
      rw [hchar] at h
      exact_mod_cast h.symm
    rw [act_eq, hsum, zero_smul, map_zero]
  lzero_char _ _ _ _ _ := Or.inl rfl

/-- The toy `KatoCore4`, with the (F) record `J1_rec` (here `r(p) = 2` at the four primes). -/
noncomputable def kCore : KatoCore4 kP (fun _ _ => False) where
  N := kN
  model := kModel
  J1_rec p hp f _ hL := by
    have h2 : r p = 2 := by
      unfold r
      split_ifs
      rfl
    exact absurd (hL.2.symm.trans h2) (by norm_num)

/-- `lem_finite_gen` for the toy, from `KatoCore4.lem_finite_gen`. -/
theorem kLemFiniteGen : LemFiniteGen kP (fun _ _ => False) := kCore.lem_finite_gen

/-- `J₁(p)(ℚ)` finite at `41, 47, 59, 71` for the toy, from `J1_finite_of` with the toy's record
(the toy has no strange characters; it does not satisfy the core's `strange_orders`, which lists
strange characters at other primes, so `KatoCore4.J1_finite` itself is not applied). -/
theorem kJ1 : ∀ p ∈ ([41, 47, 59, 71] : List ℕ), (kP.J p).Finite :=
  J1_finite_of kModel (fun _ _ _ h => h) kCore.J1_rec

/-- `Lzero` is not vacuous in the toy: at `p = 37` the orbit `true` has `L(f, 1) = 0` and `J₁(37)(ℚ)`
is infinite. -/
theorem lzero_37 : kN.Lzero (p := 37) true ∧ (kP.J 37).Infinite := by
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  have h0 : r 37 = 0 := by decide
  intro hfin
  have hinj : Function.Injective fun n : ℤ => ((0 : ℤ), (n : ZMod (r 37))) := by
    intro a b hab
    have h := congrArg Prod.snd hab
    simp only at h
    exact h
  exact Set.infinite_univ (α := ℤ) ((hfin.preimage hinj.injOn).subset fun n _ => rfl)

end Paper57.Stage4.Kato.Sanity
