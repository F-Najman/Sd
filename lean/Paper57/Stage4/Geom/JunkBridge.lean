import Paper57.Stage4.Comp.Junk
import Paper57.Stage4.Geom.Diamond

/-!
# Paper 57, Stage 4: the concrete model and the junk conventions of the unguarded `RedLink`

Stage 2's `Sieve.RedLink` is unguarded (all `p`, all `a`). For the concrete model
`Geom.tcModel` of the closed points of `X₁(p)` over `ℚ`, the diamond operators on `Y₁(p)_ℚ` are the identity outside
`DiaOK p a` (`diaYc_bad`), so track M's junk convention (`Comp.junkX`: `⟨a⟩ := id` for `p ∣ a`, `p` a prime `≥ 5`)
already holds, given it on the cusps (`junkX_tcModel_eq`). Hence the guarded `Comp.RedLinkG` for an actual reduction map
gives a model of the unguarded `RedLink` over the concrete `X` (`redLink_tcModel_of`, with track M's junk `F`, `R`).
This is satisfiability of that field alone; the joint satisfiability with the other fields over `F` is not proved
(review M, should-fix 2).
-/

namespace Paper57.Stage4.Geom

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage4.Comp

/-- Outside `DiaOK p a` the concrete diamond on closed points of `Y₁(p)_ℚ` is the identity. -/
theorem diaYc_bad {p a : ℕ} (h : ¬ DiaOK p a) (y : Y1Cl p) : diaYc a y = y := by
  unfold diaYc gstep; rw [dif_neg h]

/-- The junk convention of `Comp.junkX` already holds for the concrete model, given it on the cusps (review Geom). -/
theorem junkX_tcModel_dia (D : CuspData2)
    (hc : ∀ {p : ℕ} (a : ℕ) (c : D.Cusp p), BadDia p a → D.diaC a c = c)
    {p : ℕ} (a : ℕ) (x : (tcModel D.toCuspData).Cl p) :
    (junkX (tcModel D.toCuspData)).dia a x = (tcModel D.toCuspData).dia a x := by
  classical
  change (if BadDia p a then x else (tcModel D.toCuspData).dia a x) = _
  by_cases hb : BadDia p a
  · rw [if_pos hb]
    cases x with
    | pt h y =>
      show TCl.pt h y = TCl.pt h (diaYc a y)
      rw [diaYc_bad (fun hd => hd.2.2 hb.2.2)]
    | small h => rfl
    | cusp c =>
      show TCl.cusp c = TCl.cusp (D.diaC a c)
      exact congrArg TCl.cusp (hc a c hb).symm
  · rw [if_neg hb]

theorem junkX_eq_of {X : X1Model} (h : ∀ {p : ℕ} (a : ℕ) (x : X.Cl p), (junkX X).dia a x = X.dia a x) :
    junkX X = X := by
  obtain ⟨Cl, deg, IsCusp, dia, pt⟩ := X
  unfold junkX
  congr 1
  funext p a x
  exact h a x

/-- `junkX` does not change the concrete model (given the convention on the cusps). -/
theorem junkX_tcModel_eq (D : CuspData2)
    (hc : ∀ {p : ℕ} (a : ℕ) (c : D.Cusp p), BadDia p a → D.diaC a c = c) :
    junkX (tcModel D.toCuspData) = tcModel D.toCuspData :=
  junkX_eq_of (fun a x => junkX_tcModel_dia D hc a x)

/-- **The unguarded `RedLink` is satisfiable over the concrete model**: from the guarded `RedLinkG` of a reduction map
over the concrete `X` (and the convention `⟨a⟩ = id` on the cusps for `p ∣ a`), track M's junk construction gives a
reduction model over the same concrete `X` satisfying the unguarded `RedLink`. -/
theorem redLink_tcModel_of (D : CuspData2)
    (hc : ∀ {p : ℕ} (a : ℕ) (c : D.Cusp p), BadDia p a → D.diaC a c = c)
    {F : F2Model} {R : RedModel (tcModel D.toCuspData) F} (h : RedLinkG R) :
    ∃ (F' : F2Model) (R' : RedModel (tcModel D.toCuspData) F'), RedLink R' := by
  rw [← junkX_tcModel_eq D hc]
  exact ⟨_, junkR R, h.junk⟩

end Paper57.Stage4.Geom
