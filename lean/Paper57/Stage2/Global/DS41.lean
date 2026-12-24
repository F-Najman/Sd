import Paper57.Stage2.Global.RankZero

/-!
# Paper 57, Stage 2 (track C): `prop:DS41` (`[DSt, Proposition 4.1]`, `ℓ = 2`) on `X₁(p)`

The paper cites `prop:DS41` from Derickx–Stoll. Here it is *proved* for closed points of
`X₁(p)`, following the proof of `[DSt, Proposition 4.1]`, from the divisor-class model of
`RankZero.lean`, the commutation of `T₂` with the diamond operators (`X1PicComm`, (M)),
`lem:closed` and `[DSt, Proposition 2.2]` (`DSt22`).

Let `x` be a non-cuspidal closed point of degree `d`, `y = ⟨a⟩x`, `c = [x]`, `c₀ = [c₀]`. The
class `E = (⟨a⟩ - 1)[x - d c₀]` lies in the finite group `(⟨a⟩ - 1) J₁(p)(ℚ)`, so `A₂ E = 0`;
as `A₂` commutes with `⟨a⟩` and `A₂ c₀ = 0`, `⟨a⟩ A₂ c = A₂ c`, i.e.
`T₂y + x + 2⟨2⟩x ∼ T₂x + y + 2⟨2⟩y`, two effective divisors of degree `6d`. If `a ≡ ±2`
(`⟨2⟩x = y`) or `2a ≡ ±1` (`⟨2⟩y = x`), a common term cancels and the degree is `5d`; this is
`n = ds41n p a 2`. As `nd < gon`, the divisors are equal (`lem:closed`), so `A₂(y - x) = 0` as a
divisor, and by `[DSt, Proposition 2.2]` `y - x` is supported on the cusps; as `x` is not a cusp,
`y = x`.
-/

namespace Paper57.Stage2.Global

open Paper57 Paper57.Stage2

variable {X : X1Model}

/-- (M) The Hecke operator `T₂` and the diamond operators commute on `Pic p` (`p ≥ 5` prime,
`p ∤ a`). -/
structure X1PicComm (P : X1Pic X) : Prop where
  T2_dia : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (c : P.Pic p), ¬ p ∣ a →
    P.T2P p (P.diaP p a c) = P.diaP p a (P.T2P p c)
  dia_dia2 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (c : P.Pic p), ¬ p ∣ a →
    P.diaP p a (P.diaP p 2 c) = P.diaP p 2 (P.diaP p a c)

theorem divCls_singleton (P : X1Pic X) {p : ℕ} (z : X.Cl p) : P.divCls {z} = P.cls z := by
  simp [X1Pic.divCls]

theorem divDeg_singleton {p : ℕ} (z : X.Cl p) : X.divDeg {z} = X.deg z := by
  simp [X1Model.divDeg]

/-- Cancelling `e` from `a + b + 2e = c + e + 2f`. -/
theorem cancel_one {A : Type*} [AddCommGroup A] {a b c e f : A}
    (h : a + b + 2 • e = c + e + 2 • f) : a + b + e = c + 2 • f :=
  calc a + b + e = a + b + 2 • e - e := by abel
    _ = c + e + 2 • f - e := by rw [h]
    _ = c + 2 • f := by abel

/-- Cancelling `b` from `a + b + 2e = c + g + 2b`. -/
theorem cancel_two {A : Type*} [AddCommGroup A] {a b c e g : A}
    (h : a + b + 2 • e = c + g + 2 • b) : a + 2 • e = c + g + b :=
  calc a + 2 • e = a + b + 2 • e - b := by abel
    _ = c + g + 2 • b - b := by rw [h]
    _ = c + g + b := by abel

/-- `prop:DS41` with `ℓ = 2` for closed points of `X₁(p)`: if `(⟨a⟩ - 1) J₁(p)(ℚ)` is finite,
`A₂` kills `J₁(p)(ℚ)_tors` and `nd < gon` (`n = ds41n p a 2`), then every non-cuspidal closed
point of degree `d` is fixed by `⟨a⟩`. -/
theorem ds41 {G : X1Geom X} (hG : X1GeomLink G) {P : X1Pic X} (hP : X1PicLink P)
    (hC : X1PicComm P) {gon : ℕ → ℕ}
    (closed : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p),
      X.divDeg D₁ = X.divDeg D₂ → P.divCls D₁ = P.divCls D₂ → X.divDeg D₁ < gon p → D₁ = D₂)
    (dst22 : DSt22 P) {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : ¬ p ∣ a)
    (hfin : P.DiamondFinite p a) (htor : P.A2KillsTors p) (hgon : ds41n p a 2 * d < gon p)
    (x : X.Cl p) (hnc : ¬ X.IsCusp x) (hdeg : X.deg x = d) : X.dia a x = x := by
  have h2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨y, hy⟩ : ∃ y, y = X.dia a x := ⟨_, rfl⟩
  rw [← hy]
  have hydeg : X.deg y = d := by rw [hy, hP.dia_deg hp h5 a x ha, hdeg]
  have hy2 : X.deg (X.dia 2 y) = d := by rw [hP.dia_deg hp h5 2 y h2, hydeg]
  have hx2 : X.deg (X.dia 2 x) = d := by rw [hP.dia_deg hp h5 2 x h2, hdeg]
  -- `E = (⟨a⟩ - 1)[x - d c₀]`
  obtain ⟨c', hc'⟩ : ∃ c', c' = P.cls x - (d : ℤ) • P.cls (P.c0 p) := ⟨_, rfl⟩
  have hc'J : c' ∈ P.J p := by
    change P.pdeg p c' = 0
    rw [hc', map_sub, map_zsmul, hP.pdeg_cls hp h5, hP.pdeg_cls hp h5, hP.c0_deg hp h5, hdeg]
    simp
  have hdc' : P.diaP p a c' = P.cls y - (d : ℤ) • P.cls (X.dia a (P.c0 p)) := by
    rw [hc', map_sub, map_zsmul, hP.dia_cls hp h5 a _ ha, hP.dia_cls hp h5 a _ ha, ← hy]
  obtain ⟨E, hE⟩ : ∃ E, E = P.diaP p a c' - c' := ⟨_, rfl⟩
  have hEtor : IsOfFinAddOrder E := by
    refine isOfFinAddOrder_of_J_finite_image hfin (fun n => ⟨n • c', ?_, ?_⟩)
    · change P.pdeg p (n • c') = 0
      rw [map_nsmul, show P.pdeg p c' = 0 from hc'J, smul_zero]
    · rw [hE, map_nsmul, smul_sub]
  have hEJ : E ∈ P.J p := by
    change P.pdeg p E = 0
    rw [hE, map_sub, show P.pdeg p c' = 0 from hc'J, hdc', map_sub, map_zsmul,
      hP.pdeg_cls hp h5, hP.pdeg_cls hp h5, hydeg, hP.dia_deg hp h5 a _ ha, hP.c0_deg hp h5]
    simp
  have hAE := htor E hEJ hEtor
  -- `A₂` is additive and commutes with `⟨a⟩`
  have hA2sub : ∀ u v : P.Pic p, P.A2 p (u - v) = P.A2 p u - P.A2 p v := by
    intro u v; simp only [X1Pic.A2, map_sub, smul_sub]; abel
  have hA2zsmul : ∀ (n : ℤ) (u : P.Pic p), P.A2 p (n • u) = n • P.A2 p u := by
    intro n u; simp only [X1Pic.A2, map_zsmul, smul_sub, smul_comm n (2 : ℕ)]
  have hA2comm : ∀ u : P.Pic p, P.A2 p (P.diaP p a u) = P.diaP p a (P.A2 p u) := by
    intro u
    simp only [X1Pic.A2, map_sub, map_nsmul, hC.T2_dia hp h5 a u ha, hC.dia_dia2 hp h5 a u ha]
  have key : P.diaP p a (P.A2 p (P.cls x)) = P.A2 p (P.cls x) := by
    have h1 : P.A2 p E = P.diaP p a (P.A2 p (P.cls x)) - P.A2 p (P.cls x) := by
      rw [hE, hA2sub, hA2comm, hc', hA2sub, hA2zsmul, hP.A2_c0 hp h5, smul_zero, sub_zero]
    rw [h1] at hAE
    exact sub_eq_zero.mp hAE
  -- the linear equivalence `T₂y + x + 2⟨2⟩x ∼ T₂x + y + 2⟨2⟩y`
  have e1 : P.diaP p a (P.cls x) = P.cls y := by rw [hP.dia_cls hp h5 a x ha, ← hy]
  have e2 : P.diaP p a (P.T2P p (P.cls x)) = P.divCls (P.T2 y) := by
    rw [← hC.T2_dia hp h5 a _ ha, e1, hP.T2_cls hp h5]
  have e3 : P.diaP p a (P.diaP p 2 (P.cls x)) = P.cls (X.dia 2 y) := by
    rw [hC.dia_dia2 hp h5 a _ ha, e1, hP.dia_cls hp h5 2 y h2]
  have e4 : P.T2P p (P.cls x) = P.divCls (P.T2 x) := (hP.T2_cls hp h5 x).symm
  have e5 : P.diaP p 2 (P.cls x) = P.cls (X.dia 2 x) := hP.dia_cls hp h5 2 x h2
  have hcls : P.divCls (P.T2 y) + P.cls x + 2 • P.cls (X.dia 2 x) =
      P.divCls (P.T2 x) + P.cls y + 2 • P.cls (X.dia 2 y) := by
    have k2 := key
    simp only [X1Pic.A2, map_sub, map_nsmul] at k2
    rw [e2, e1, e3, e4, e5] at k2
    calc P.divCls (P.T2 y) + P.cls x + 2 • P.cls (X.dia 2 x)
        = (P.divCls (P.T2 y) - P.cls y - 2 • P.cls (X.dia 2 y)) + P.cls x
            + 2 • P.cls (X.dia 2 x) + P.cls y + 2 • P.cls (X.dia 2 y) := by abel
      _ = (P.divCls (P.T2 x) - P.cls x - 2 • P.cls (X.dia 2 x)) + P.cls x
            + 2 • P.cls (X.dia 2 x) + P.cls y + 2 • P.cls (X.dia 2 y) := by rw [k2]
      _ = P.divCls (P.T2 x) + P.cls y + 2 • P.cls (X.dia 2 y) := by abel
  have hT2y := hP.T2_deg hp h5 y
  have hT2x := hP.T2_deg hp h5 x
  -- the target equality of divisors, for `[DSt, Proposition 2.2]`
  have htarget : P.T2D {y} + {x} + 2 • ({x} : Multiset (X.Cl p)).map (X.dia 2) =
      P.T2D {x} + {y} + 2 • ({y} : Multiset (X.Cl p)).map (X.dia 2) := by
    simp only [X1Pic.T2D, Multiset.singleton_bind, Multiset.map_singleton]
    unfold ds41n at hgon
    split_ifs at hgon with hcase
    · -- `n = 5`
      have hA : (a % p = 2 % p ∨ (a + 2) % p = 0) → X.dia 2 x = y := by
        rintro (h | h)
        · rw [hy]
          exact (hG.dia_congr_cl hp h5 h2
            (Or.inl ((ZMod.natCast_eq_natCast_iff' a 2 p).mpr h)) x).symm
        · rw [hy]
          exact (hG.dia_congr_cl hp h5 h2 (Or.inr ((add_mod_eq_zero_iff a 2).mp h)) x).symm
      have hB : ((a * 2) % p = 1 ∨ (a * 2 + 1) % p = 0) → X.dia 2 y = x := by
        rintro (h | h)
        · rw [hy, ← hG.dia_mul_cl hp h5 h2 ha,
            hG.dia_pm1_cl hp h5 (Or.inl (by rw [mul_comm]; exact h))]
        · have h2a : (2 * a) % p = p - 1 := by
            rw [mod_eq_pred_iff hp2, mul_comm]
            have := (add_mod_eq_zero_iff (p := p) (a * 2) 1).mp h
            rw [this, Nat.cast_one]
          rw [hy, ← hG.dia_mul_cl hp h5 h2 ha, hG.dia_pm1_cl hp h5 (Or.inr h2a)]
      rcases hcase with h | h | h | h
      rotate_left 2
      all_goals first
        | (have h2y := hB (by tauto)
           rw [h2y] at hcls ⊢
           have e := closed hp h5 (P.T2 y + 2 • {X.dia 2 x}) (P.T2 x + {y} + {x})
             (by simp only [divDeg_add, divDeg_nsmul, divDeg_singleton, hT2x, hT2y, hydeg, hdeg,
               hx2]; ring)
             (by
               simp only [P.divCls_add, P.divCls_nsmul, divCls_singleton]
               exact cancel_two hcls)
             (by simp only [divDeg_add, divDeg_nsmul, divDeg_singleton, hT2y, hydeg, hx2]; omega)
           calc P.T2 y + {x} + 2 • {X.dia 2 x} = (P.T2 y + 2 • {X.dia 2 x}) + {x} := by abel
             _ = (P.T2 x + {y} + {x}) + {x} := by rw [e]
             _ = P.T2 x + {y} + 2 • {x} := by abel)
        | (have h2x := hA (by tauto)
           rw [h2x] at hcls ⊢
           have e := closed hp h5 (P.T2 y + {x} + {y}) (P.T2 x + 2 • {X.dia 2 y})
             (by simp only [divDeg_add, divDeg_nsmul, divDeg_singleton, hT2x, hT2y, hydeg, hdeg,
               hy2]; ring)
             (by
               simp only [P.divCls_add, P.divCls_nsmul, divCls_singleton]
               exact cancel_one hcls)
             (by simp only [divDeg_add, divDeg_singleton, hT2y, hydeg, hdeg]; omega)
           calc P.T2 y + {x} + 2 • {y} = (P.T2 y + {x} + {y}) + {y} := by abel
             _ = (P.T2 x + 2 • {X.dia 2 y}) + {y} := by rw [e]
             _ = P.T2 x + {y} + 2 • {X.dia 2 y} := by abel)
    · -- the general case, `n = 6`
      exact closed hp h5 _ _
        (by simp only [divDeg_add, divDeg_nsmul, divDeg_singleton, hT2x, hT2y, hydeg, hdeg,
          hx2, hy2])
        (by simpa only [P.divCls_add, P.divCls_nsmul, divCls_singleton] using hcls)
        (by simp only [divDeg_add, divDeg_nsmul, divDeg_singleton, hT2y, hydeg, hx2]; omega)
  obtain ⟨C₁, C₂, -, hC₂, hCC⟩ := dst22 hp h5 {y} {x} htarget
  have hx : x ∈ ({y} : Multiset (X.Cl p)) + C₂ := by
    rw [hCC]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self x))
  rcases Multiset.mem_add.mp hx with h | h
  · exact Multiset.mem_singleton.mp h |>.symm
  · exact absurd (hC₂ x h) hnc

end Paper57.Stage2.Global
