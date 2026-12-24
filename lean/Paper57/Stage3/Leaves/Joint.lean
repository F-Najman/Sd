import Paper57.Stage3.Leaves.Sanity

/-! A joint toy model in which the hypotheses of
`CuspFrob.frob2_cusp_frob_of` hold jointly (`X1GeomLink` and `Frob2CuspInputs`), with a non-rational
cusp on which `σ₂`, `⟨2⟩` and `Φ` act non-trivially at `p = 5` (as on `X₁(5)`: two non-rational cusps
over `ℚ(√5)`, swapped by `⟨2⟩` and by the Frobenius at the inert prime `2`). -/

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage3.Lemmas
  Paper57.Stage3.Leaves

namespace Paper57.Stage3.Leaves.Joint

/-- the non-trivial character of `Δ(5)` at `p = 5`, trivial for `p ≠ 5` -/
def chi (p a : ℕ) : Bool := decide (p = 5) && (decide (a % 5 = 2) || decide (a % 5 = 3))

theorem chi_mul {p a b : ℕ} (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    chi p (a * b) = xor (chi p a) (chi p b) := by
  by_cases hp : p = 5
  · subst hp
    have ha' : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    have hb' : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
    unfold chi
    rw [Nat.mul_mod]
    rcases ha' with h | h | h | h <;> rcases hb' with h' | h' | h' | h' <;> simp [h, h']
  · simp [chi, hp]

theorem chi_pm1 {p a : ℕ} (h5 : 5 ≤ p) (h : a % p = 1 ∨ a % p = p - 1) : chi p a = false := by
  by_cases hp : p = 5
  · subst hp
    rcases h with h | h <;> simp [chi, h]
  · simp [chi, hp]

abbrev jX : X1Model where
  Cl _ := Unit
  deg _ := 2
  IsCusp _ := True
  dia _ x := x
  pt _ := ()

abbrev jG : X1Geom jX where
  Γ := Bool × Bool
  Pt _ := Bool
  cl _ := ()
  gal := fun {p} σ y => xor (if p = 5 then σ.1 else σ.2) y
  gdia := fun {p} a y => xor (chi p a) y
  autOrd _ := 2
  CMIn _ := False

theorem jLink : X1GeomLink jG where
  curve_valid := fun {p} _ _ =>
    { deg_pos := fun _ => Nat.two_pos
      ncard_fibre := fun x => by
        have : (jG.curve p).fibre x = (Set.univ : Set Bool) := by
          ext y; simp [GCurve.fibre]
        rw [this, Set.ncard_univ]; simp
      cl_gal := fun _ _ => rfl
      trans := fun y y' _ => ⟨(xor y y', xor y y'), by
        show xor (if p = 5 then xor y y' else xor y y') y = y'
        cases y <;> cases y' <;> simp⟩ }
  cl_gdia _ _ _ _ _ := rfl
  gdia_mul := fun {p} _ _ a b y ha hb => by
    show xor (chi p (a * b)) y = xor (chi p a) (xor (chi p b) y)
    rw [chi_mul ha hb]; cases chi p a <;> cases chi p b <;> cases y <;> rfl
  gdia_pm1 := fun {p} _ h5 a y h => by
    show xor (chi p a) y = y
    rw [chi_pm1 h5 h]; cases y <;> rfl
  fixed_cm _ _ _ _ _ _ hnc _ := absurd trivial hnc
  silverberg _ _ _ hnc _ := absurd trivial hnc

abbrev jF : F2Model where
  Pt _ := Unit
  kind _ := FKind.nonRatCusp
  deg _ := 2
  dia _ x := x

abbrev jD : Frob2.Frob2Data jF where
  Geo _ := Bool
  cl _ := ()
  frob := fun {p} g => xor (chi p 2) g
  gdia := fun {p} a g => xor (chi p a) g

theorem sig2 (p : ℕ) : (if p = 5 then true else false) = chi p 2 := by
  by_cases h : p = 5 <;> simp [chi, h]

def jJ : CuspFrob.Frob2CuspInputs jG jD where
  sigma2 := (true, false)
  red x := x
  cusp_gal := fun {p} _ _ => Or.inl fun x _ => by
    show xor (if p = 5 then true else false) x = xor (chi p 2) x
    rw [sig2]
  red_surj _ _ g _ := ⟨g, ⟨trivial, Nat.one_lt_two⟩, rfl⟩
  red_dia _ _ _ _ := rfl
  red_frob := fun {p} _ _ x _ => by
    show xor (if p = 5 then true else false) x = xor (chi p 2) x
    rw [sig2]

/-- the theorem applies to the joint model -/
theorem joint : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ g : jD.Geo p,
    jF.kind (jD.cl g) = FKind.nonRatCusp → jD.frob g = jD.gdia 2 g ∨ jD.gdia 2 (jD.frob g) = g :=
  CuspFrob.frob2_cusp_frob_of jLink jJ

/-- and at `p = 5` it is not vacuous: there is a geometric point over a non-rational cusp, and `Φ`
and `⟨2⟩` move it -/
example : jF.kind (jD.cl (p := 5) true) = FKind.nonRatCusp ∧ jD.frob (p := 5) true = false ∧
    jD.gdia (p := 5) 2 true = false := by decide

end Paper57.Stage3.Leaves.Joint

