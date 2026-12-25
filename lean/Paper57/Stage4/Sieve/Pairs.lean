import Paper57.Stage4.Sieve.Link

/-!
# Paper 57, Stage 4, track S: the diamond action and the pair tasks of the sieve

Generic lemmas for the pair records (`pair8` at `41` and `43`): the archive's pair sieve
(`degree16/pair_sieve.py`) tests the divisors `α A₃ (x_i + σ^d x_j)` for sources `i ≤ j` and shifts
`d` (`d ≤ k/2` if `i = j`), with `σ` the archive's diamond generator of order `k = #Δ(p)`. To cover
all pairs `{⟨b₁⟩x_i, ⟨b₂⟩x_j}` we write `⟨b⟩ = σ^n` (`dia_eq_iter`, from a finite check that `σ`
generates `Δ(p)`), and move the pair by `σ^{n₁}` (`pair_eq_map`). The diamond facts used are those of
`F2Equiv` and `F2DiaLink` (inputs of the Stage 3 endpoint); `heckeEquiv_of` builds Stage 2's
`HeckeEquiv` for the generator `σ` from them.
-/

namespace Paper57.Stage4.Sieve

open Paper57.Stage2.Sieve Paper57.Stage3.Unify Paper57.Stage2.Stab

variable {F : F2Model} {H : HeckeF2 F} {p : ℕ}

lemma isDiamondOrder_mod' {p a k : ℕ} (h : Paper57.IsDiamondOrder p a k) :
    Paper57.IsDiamondOrder p (a % p) k := by
  have e : ∀ j, (a % p) ^ j % p = a ^ j % p := fun j => (Nat.pow_mod a j p).symm
  unfold Paper57.IsDiamondOrder at h ⊢
  simp only [e]
  exact h

/-- `σ^n = ⟨a^n⟩` on points. -/
lemma iter_eq_dia_pow (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a : ℕ} (ha : ¬ p ∣ a) :
    ∀ (n : ℕ) (y : F.Pt p), (F.dia a)^[n] y = F.dia (a ^ n) y := by
  intro n
  induction n with
  | zero => intro y; simp [DL.dia_one hp h5 y]
  | succ n ih =>
    intro y
    have han : ¬ p ∣ a ^ n := fun h => ha (hp.dvd_of_dvd_pow h)
    rw [Function.iterate_succ_apply, ih, ← DL.dia_mul hp h5 _ _ _ han ha, pow_succ]

/-- `σ^k = 1` on points if `⟨a⟩` has order `k`. -/
lemma iter_period (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a k : ℕ}
    (hk : Paper57.IsDiamondOrder p a k) (y : F.Pt p) : (F.dia a)^[k] y = y := by
  have ha := not_dvd_of_isDiamondOrder hp hk
  rw [iter_eq_dia_pow DL hp h5 ha, DL.dia_mod hp h5]
  rcases hk.2.1 with h | h
  · rw [h, DL.dia_one hp h5]
  · rw [h, E.dia_neg hp h5]

/-- Stage 2's `HeckeEquiv` for the generator `⟨a⟩` of order `k`. -/
lemma heckeEquiv_of (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a k : ℕ}
    (hk : Paper57.IsDiamondOrder p a k) : HeckeEquiv F H p a k :=
  have ha := not_dvd_of_isDiamondOrder hp hk
  { deg_dia := E.deg_dia hp h5 a ha
    kind_dia := E.kind_dia hp h5 a ha
    dia_period := iter_period E DL hp h5 hk
    A_dia := E.A_dia hp h5 a ha
    principal_dia := E.principal_dia hp h5 a ha }

/-- **Every diamond is a power of the generator**, given the finite check `hgen` that every residue
`0 < c < p` is `± a₀^n` (`a₀ = a mod p`, `n < k`). -/
lemma dia_eq_iter (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a k : ℕ}
    (hk : Paper57.IsDiamondOrder p a k)
    (hgen : ∀ c, 0 < c → c < p → ∃ n < k, c = (a % p) ^ n % p ∨ c = ((p - 1) * (a % p) ^ n) % p)
    {b : ℕ} (hb : ¬ p ∣ b) : ∃ n < k, ∀ y : F.Pt p, F.dia b y = (F.dia a)^[n] y := by
  have hp2 := hp.two_le
  have ha0 : ¬ p ∣ a % p := by
    intro h; exact not_dvd_of_isDiamondOrder hp hk ((Nat.dvd_mod_iff (dvd_refl p)).1 h)
  have hfun : (F.dia a : F.Pt p → F.Pt p) = F.dia (a % p) := funext (DL.dia_mod hp h5 a)
  have hb0 : 0 < b % p := Nat.pos_of_ne_zero fun h => hb (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨n, hn, hc⟩ := hgen (b % p) hb0 (Nat.mod_lt _ (by omega))
  refine ⟨n, hn, fun y => ?_⟩
  rw [hfun, iter_eq_dia_pow DL hp h5 ha0, DL.dia_mod hp h5 b]
  have hpow : ¬ p ∣ (a % p) ^ n := fun h => ha0 (hp.dvd_of_dvd_pow h)
  rcases hc with hc | hc
  · rw [hc, ← DL.dia_mod hp h5]
  · have hm1 : ¬ p ∣ p - 1 := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    rw [hc, ← DL.dia_mod hp h5, DL.dia_mul hp h5 _ _ _ hm1 hpow, E.dia_neg hp h5]

/-- **Moving a pair**: if `⟨b₁⟩ = σ^{n₁}`, `⟨b₂⟩ = σ^{n₂}`, then
`{⟨b₁⟩x, ⟨b₂⟩z} = σ^{n₁} {x, σ^d z}` with `d = (n₂ + k - n₁) mod k < k`. -/
lemma pair_eq_map (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a k : ℕ}
    (hk : Paper57.IsDiamondOrder p a k) {n₁ n₂ : ℕ} (h₁ : n₁ < k) (_h₂ : n₂ < k) (x z : F.Pt p) :
    ({(F.dia a)^[n₁] x, (F.dia a)^[n₂] z} : Multiset (F.Pt p)) =
      ({x, (F.dia a)^[(n₂ + k - n₁) % k] z} : Multiset (F.Pt p)).map ((F.dia a)^[n₁]) := by
  have HE := heckeEquiv_of E DL hp h5 hk
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  congr 2
  rw [← Function.iterate_add_apply]
  conv_lhs => rw [HE.iter_mod]
  conv_rhs => rw [HE.iter_mod]
  congr 1
  have hk0 : 0 < k := hk.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show n₁ + (n₂ + k - n₁) = n₂ + k by omega,
    Nat.add_mod_right]

/-- Moving the divisor operator `D` (`A_q`, `(σ - 1) A_q`) along `σ^m` preserves non-principality. -/
lemma not_principal_map {a k : ℕ} (HE : HeckeEquiv F H p a k) (D : Multiset (F.Pt p) → F.Div p)
    (hD : ∀ m Z, D (Z.map ((F.dia a)^[m])) = F.tr ((F.dia a)^[m]) (D Z)) (m : ℕ)
    (Z : Multiset (F.Pt p)) : ¬ H.Principal (D (Z.map ((F.dia a)^[m]))) ↔ ¬ H.Principal (D Z) := by
  rw [hD, HE.principal_iter]

/-- **All pairs from the pair tasks.** Let `x, y` be two points and `D` a divisor operator compatible
with `σ`. If `D {x, σ^d x}` (`d ≤ k/2`), `D {x, σ^d y}` (`d < k`) and `D {y, σ^d y}` (`d ≤ k/2`) are not
principal, then `D {⟨b₁⟩u, ⟨b₂⟩v}` is not principal for all `u, v ∈ {x, y}` and all `b₁, b₂` prime
to `p`. -/
theorem pair_all (E : F2Equiv F H) (DL : F2DiaLink F) (hp : p.Prime) (h5 : 5 ≤ p) {a k : ℕ}
    (hk : Paper57.IsDiamondOrder p a k)
    (hgen : ∀ c, 0 < c → c < p → ∃ n < k, c = (a % p) ^ n % p ∨ c = ((p - 1) * (a % p) ^ n) % p)
    (D : Multiset (F.Pt p) → F.Div p)
    (hD : ∀ m Z, D (Z.map ((F.dia a)^[m])) = F.tr ((F.dia a)^[m]) (D Z)) {x y : F.Pt p}
    (hxx : ∀ d < k, d ≤ k / 2 → ¬ H.Principal (D {x, (F.dia a)^[d] x}))
    (hxy : ∀ d < k, ¬ H.Principal (D {x, (F.dia a)^[d] y}))
    (hyy : ∀ d < k, d ≤ k / 2 → ¬ H.Principal (D {y, (F.dia a)^[d] y}))
    (u v : F.Pt p) (hu : u = x ∨ u = y) (hv : v = x ∨ v = y) (b₁ b₂ : ℕ) (hb₁ : ¬ p ∣ b₁)
    (hb₂ : ¬ p ∣ b₂) : ¬ H.Principal (D {F.dia b₁ u, F.dia b₂ v}) := by
  have HE := heckeEquiv_of E DL hp h5 hk
  have hk0 : 0 < k := hk.1
  -- the pairs `{u, σ^d v}` with `d < k`
  have hsame : ∀ w, (∀ d < k, d ≤ k / 2 → ¬ H.Principal (D {w, (F.dia a)^[d] w})) →
      ∀ d < k, ¬ H.Principal (D {w, (F.dia a)^[d] w}) := by
    intro w hw d hd
    by_cases hd2 : d ≤ k / 2
    · exact hw d hd hd2
    have e : ({w, (F.dia a)^[d] w} : Multiset (F.Pt p)) =
        ({(F.dia a)^[d] w, (F.dia a)^[0] w} : Multiset (F.Pt p)) := by
      rw [Multiset.pair_comm]; rfl
    rw [e, pair_eq_map E DL hp h5 hk hd hk0, not_principal_map HE D hD]
    exact hw _ (Nat.mod_lt _ hk0) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have c1 := hsame x hxx
  have c4 := hsame y hyy
  have c3 : ∀ d < k, ¬ H.Principal (D {y, (F.dia a)^[d] x}) := by
    intro d hd
    have e : ({y, (F.dia a)^[d] x} : Multiset (F.Pt p)) =
        ({(F.dia a)^[d] x, (F.dia a)^[0] y} : Multiset (F.Pt p)) := by
      rw [Multiset.pair_comm]; rfl
    rw [e, pair_eq_map E DL hp h5 hk hd hk0, not_principal_map HE D hD]
    exact hxy _ (Nat.mod_lt _ hk0)
  obtain ⟨n₁, hn₁, e₁⟩ := dia_eq_iter E DL hp h5 hk hgen hb₁
  obtain ⟨n₂, hn₂, e₂⟩ := dia_eq_iter E DL hp h5 hk hgen hb₂
  rw [e₁, e₂, pair_eq_map E DL hp h5 hk hn₁ hn₂, not_principal_map HE D hD]
  have hlt := Nat.mod_lt (n₂ + k - n₁) hk0
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact c1 _ hlt
  · exact hxy _ hlt
  · exact c3 _ hlt
  · exact c4 _ hlt

end Paper57.Stage4.Sieve
