import Paper57.Stage4.Kato.Sanity
import Paper57.Stage4.Kato.Keys
import Paper57.Stage4.Kato.Y73

/-!
# Paper 57, Stage 4, track K: a joint toy for the key links, `HeckeNewCore` and `J_Y`

A toy, not a model of the modular curves. Over the toy `KatoModel` of `Sanity.lean`
(`Pic p = ℤ × ℤ/r(p)`, orbits `true` with `L(f, 1) = 0` iff `r(p) = 0`, and `false`):

* `FIData` with `Pic(X_H) = Pic(X₁(p))` at every key, `t = 0`; track J's `KatoData` with `A_q = 0`, the
  Hecke algebra `{0, 1}` and `KillsL0 α` meaning "`α` kills the second coordinate on `J_H(ℚ)`";
* `HeckeOps` with `T_q = (q + 1)` (so `A_q = T_q - 1 - q⟨q⟩ = 0`), and an instance of the core's
  `HeckeNewCore` (all seven fields);
* the links `TrivKeyLink` (identity) and `HKeyLink` (identity pull-back) at every key, so
  `KatoKeys4`; with records `KatoKey` (`κ = 0`, `q = 3`) a `KatoBundle4`, and `katoInputs_of`,
  `KatoBundle4.premise_cusps`, `premise43`, `premise61` are applied;
* `Y73KatoLink` over track F's toy `Y73Data` (`Leaves.Sanity.yD`, `Pic(Y) = ℤ`, so `J_Y(ℚ) = 0`:
  degenerate), and `y73_finite_of` is applied.

Joint satisfiability of these structures together with the toy `KatoModel` (the `kill` fields are
non-vacuous: `0` is in the Hecke algebra and kills the `A_f` with `L(f, 1) = 0`); not a model of the
whole endpoint.
-/

namespace Paper57.Stage4.Kato.Sanity

open Paper57 Paper57.Stage2 Paper57.Stage2.Global Paper57.Stage2.Sieve Paper57.Stage2.FI
  Paper57.Stage2.Hecke Paper57.Stage3.Unify Paper57.Stage3.Kato

/-- One closed point of `X₁(p)_{𝔽₂}` per level. -/
abbrev kF : F2Model where
  Pt _ := Unit
  kind _ := FKind.ordinary
  deg _ := 1
  dia _ y := y

/-- `FIData` with `Pic(X_H) = ℤ × ℤ/r(p)` at every key and `t = 0`. -/
abbrev kFD : FIData kX kF where
  Cl _ _ := Unit
  IsCusp _ := False
  Pt _ _ := Unit
  red _ := 0
  push _ := 0
  pushF _ := 0
  FormalImm _ _ _ := True
  Pic p _ := kP.Pic p
  pdeg p _ := kP.pdeg p
  Tgt _ _ := Unit
  t _ _ := 0
  TgtF _ _ := Unit
  redT _ _ := 0

/-- Track J's data: `A_q = 0`, the Hecke algebra `{0, 1}`, `KillsL0 α` iff `α` kills the second
coordinate on `J_H(ℚ)`. -/
abbrev kK : KatoData kFD where
  Aq _ _ _ := 0
  Hecke _ _ := {α | α = 0 ∨ α = AddMonoidHom.id _}
  KillsL0 p k α := ∀ c ∈ kFD.J p k, (α c).2 = 0

/-- `T_q x = (q + 1) x`, `T_q = q + 1` on `Pic`. -/
abbrev kT : HeckeOps kP kF where
  Tq q x := Multiset.replicate (q + 1) x
  TqP _ q := (q + 1) • AddMonoidHom.id _
  TqF q y := Multiset.replicate (q + 1) y

theorem kAq (p q : ℕ) (c : kP.Pic p) : kT.AqP p q c = 0 := by
  rw [HeckeOps.AqP_apply]
  change (q + 1) • c - c - q • c = 0
  rw [add_smul, one_smul]
  abel

theorem kHecke_J {p k : ℕ} {α : kFD.Pic p k →+ kFD.Pic p k} (hα : α ∈ kK.Hecke p k) {c : kFD.Pic p k}
    (hc : c ∈ kFD.J p k) : α c ∈ kFD.J p k := by
  rcases hα with rfl | rfl
  · change kFD.pdeg p k 0 = 0
    exact map_zero _
  · exact hc

/-- The link at every key with `H` trivial: the identity. -/
def kTriv (p k : ℕ) : TrivKeyLink kFD kK kT kN p k where
  e := AddMonoidHom.id _
  e_inj := Function.injective_id
  e_J _ h := h
  e_Aq q _ c _ := by
    change (0 : kP.Pic p) = kT.AqP p q c
    rw [kAq]
  hecke_J _ hα _ hc := kHecke_J hα hc
  kill _ _ hk f hf c hc := by
    obtain ⟨rfl, -⟩ := hf
    exact hk c hc

/-- The link at every key with `H` non-trivial: the identity pull-back (the toy characters are
trivial, so every orbit is trivial on `H`). -/
def kHLink (p k idx : ℕ) : HKeyLink kFD kK kN p k idx where
  pb := AddMonoidHom.id _
  decomp := by
    refine (Set.finite_singleton (0 : kP.Pic p)).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hf⟩
    have hb : b = 0 := hf true (by
      change orderOf (1 : DirichletCharacter ℂ p) ∣ idx
      rw [orderOf_one]
      exact one_dvd idx)
    have ha' : a = 0 := ha
    simp [ha', hb]
  hecke_J _ hα _ hc := kHecke_J hα hc
  kill _ _ hk f _ hf c hc := by
    obtain ⟨rfl, -⟩ := hf
    exact hk c hc
  torsion_b _ _ _ _ _ := rfl

/-- The per-key links of the toy. -/
def kKeys : KatoKeys4 kFD kK kT kN where
  triv pk _ := kTriv pk.1 pk.2
  h61 := kHLink 61 21 15
  h67 := kHLink 67 21 11
  h97 := kHLink 97 20 8

/-- The specialisation, the `𝔽₂` Hecke data (`A_q = 0`, every divisor principal), the rational cusps
and the reduction of classes of the toy. -/
abbrev kR : RedModel kX kF := ⟨fun _ => {()}⟩
noncomputable abbrev kH : HeckeF2 kF := ⟨fun _ => 0, fun _ => True⟩
abbrev kRC : RatCusps kX := ⟨fun _ => True⟩
abbrev kRP : X1RedPic kP kR := { PicF := fun _ => Unit, clsF := fun _ => (), redP := fun _ => 0 }

theorem unit_multiset_eq {s t : Multiset Unit} (h : Multiset.card s = Multiset.card t) : s = t := by
  have hs : s = Multiset.replicate (Multiset.card s) () :=
    Multiset.eq_replicate_card.mpr fun b _ => rfl
  have ht : t = Multiset.replicate (Multiset.card t) () :=
    Multiset.eq_replicate_card.mpr fun b _ => rfl
  rw [hs, ht, h]

/-- **The core's `HeckeNewCore`** holds in the toy (all seven fields). -/
theorem kHN : HeckeNewCore kR kH kP kRC kRP kT where
  c0_rat _ _ _ := trivial
  Tq_cls p _ _ q _ _ _ x := by
    rw [X1Pic.divCls_replicate]
    rfl
  A_def p _ _ q _ _ _ y := by
    change (0 : kF.Div p) = _
    rw [show kT.TqF q y = Multiset.replicate (q + 1) y from rfl]
    simp only [F2Model.divOf, Multiset.map_replicate, Multiset.sum_replicate]
    rw [add_smul, one_smul, natCast_zsmul]
    abel
  red_Tq p _ _ q _ _ _ x := unit_multiset_eq (by simp)
  principal_of_cls _ _ _ _ _ := trivial
  torsion_b p _ _ q _ _ _ c _ _ := kAq p q c
  Tq_rat _ _ _ q _ _ _ c _ := by
    change Multiset.replicate (q + 1) c = c ::ₘ Multiset.replicate q c
    rw [Multiset.replicate_succ]

/-- Track J's `KatoInputs` for the toy, from `katoInputs_of`. -/
theorem kKatoInputs : KatoInputs kFD kK := katoInputs_of kModel kHN kKeys

/-- A record at every key: `κ = 0` (in the Hecke algebra, kills the `A_f` with `L(f, 1) = 0`),
`q = 3`. -/
def kKey (p k : ℕ) : KatoKey kFD kK p k where
  ι := Unit
  κ _ := 0
  q _ := 3
  emb := 0
  t_eq _ _ := rfl
  q_mem _ := by decide
  hecke _ := Or.inl rfl
  kill _ _ _ := rfl

/-- The toy `KatoBundle4`. -/
def kBundle : KatoBundle4 kFD kT kN where
  K := kK
  keys := kKeys
  cusps r _ := kKey r.p r.key
  k43 := kKey 43 key43
  k61 := kKey 61 key61fi

/-- The three premise fields for the toy, from the Stage 4 inputs. -/
theorem kPremises : (∀ r ∈ cuspTable, kFD.Premise r.p r.key) ∧ kFD.Premise 43 key43 ∧
    kFD.Premise 61 key61fi :=
  ⟨kBundle.premise_cusps kModel kHN, kBundle.premise43 kModel kHN, kBundle.premise61 kModel kHN⟩

/-- The diamond operators of the toy form an action. -/
theorem kPicDia : X1PicDia kP := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- `Y73KatoLink` over track F's toy `Y73Data` (`Pic(Y) = ℤ`, `s = 1`; degenerate: `J_Y(ℚ) = 0`). -/
def kY73 : Y73KatoLink Paper57.Stage3.Leaves.Sanity.yD kP kN where
  pb := AddMonoidHom.inl ℤ (ZMod (r 73))
  pb_J _ h := h
  pb_s _ := rfl
  s_J _ h := h
  decomp := (Set.finite_singleton (0 : ℤ)).subset fun _ hc => hc.1

/-- `lem:finite` for the toy `J_Y`, from `y73_finite_of`. -/
theorem kY73finite : ((fun c => Paper57.Stage3.Leaves.Sanity.yD.sP c - c) ''
    {c | Paper57.Stage3.Leaves.Sanity.yD.pdeg c = 0}).Finite :=
  y73_finite_of kModel kPicDia (fun _ h => h) kY73

end Paper57.Stage4.Kato.Sanity
