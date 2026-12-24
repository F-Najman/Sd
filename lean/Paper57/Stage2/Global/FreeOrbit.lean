import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Set.Card

/-!
# Paper 57, Stage 2 (track C): free cyclic orbits on a finite set

The combinatorial core of `lem:orbits` b): if a map `f` sends a finite set `s` to itself and
every point of `s` has exact period `o` (`f^[k] y = y ↔ o ∣ k`), then `s` is a disjoint union of
orbits of length `o`, so `o ∣ #s`; and if `#s = o`, then `s` is the orbit of any of its points.
-/

namespace Paper57.Stage2.Global

variable {α : Type*} [DecidableEq α] (f : α → α) (o : ℕ)

/-- The orbit `{y, f y, …, f^[o-1] y}`. -/
def orbitOf (y : α) : Finset α := (Finset.range o).image (fun i => f^[i] y)

variable {f o}

omit [DecidableEq α] in
theorem iterate_mem {s : Finset α} (hmaps : ∀ y ∈ s, f y ∈ s) {y : α} (hy : y ∈ s) :
    ∀ i, f^[i] y ∈ s := by
  intro i
  induction i with
  | zero => simpa using hy
  | succ i ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih

/-- The orbit of a point of exact period `o` lies in `s` and has `o` elements. -/
theorem orbitOf_sub_card {s : Finset α} (hmaps : ∀ y ∈ s, f y ∈ s)
    (hper : ∀ y ∈ s, ∀ k, f^[k] y = y ↔ o ∣ k) {y : α} (hy : y ∈ s) :
    orbitOf f o y ⊆ s ∧ (orbitOf f o y).card = o := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact iterate_mem hmaps hy i
  · rw [orbitOf, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only at hij
    -- `z = f^[min i j] y` is periodic with period `|i - j| < o`
    have key : ∀ i j, i < o → j < o → f^[i] y = f^[j] y → i ≤ j → i = j := by
      intro i j hi hj hij hle
      have hz : f^[i] y ∈ s := iterate_mem hmaps hy i
      have key : f^[j - i] (f^[i] y) = f^[i] y := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact hij.symm
      have hdvd := ((hper _ hz (j - i)).mp key)
      rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
      · omega
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    rcases le_total i j with hle | hle
    · exact key i j hi hj hij hle
    · exact (key j i hj hi hij.symm hle).symm

/-- The complement of an orbit is again mapped to itself. -/
theorem maps_sdiff_orbitOf {s : Finset α} (ho : 0 < o) (hmaps : ∀ y ∈ s, f y ∈ s)
    (hper : ∀ y ∈ s, ∀ k, f^[k] y = y ↔ o ∣ k) {y : α} (hy : y ∈ s) :
    ∀ z ∈ s \ orbitOf f o y, f z ∈ s \ orbitOf f o y := by
  intro z hz
  rw [Finset.mem_sdiff] at hz ⊢
  refine ⟨hmaps z hz.1, fun hfz => hz.2 ?_⟩
  simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hfz ⊢
  obtain ⟨i, _, hi⟩ := hfz
  have hzo : f^[o] z = z := (hper z hz.1 o).mpr dvd_rfl
  have hyo : Function.IsPeriodicPt f o y := (hper y hy o).mpr dvd_rfl
  refine ⟨(o - 1 + i) % o, Nat.mod_lt _ ho, ?_⟩
  rw [hyo.iterate_mod_apply, Function.iterate_add_apply, hi, ← Function.iterate_succ_apply,
    Nat.succ_eq_add_one, Nat.sub_add_cancel ho, hzo]

/-- `o` divides `#s`. -/
theorem free_orbit_dvd (ho : 0 < o) :
    ∀ s : Finset α, (∀ y ∈ s, f y ∈ s) → (∀ y ∈ s, ∀ k, f^[k] y = y ↔ o ∣ k) → o ∣ s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hmaps hper
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    obtain ⟨hsub, hcard⟩ := orbitOf_sub_card hmaps hper hy
    have hyO : y ∈ orbitOf f o y := by
      simp only [orbitOf, Finset.mem_image, Finset.mem_range]
      exact ⟨0, ho, rfl⟩
    have hss : s \ orbitOf f o y ⊂ s := Finset.sdiff_ssubset hsub ⟨y, hyO⟩
    have h1 := ih _ hss (maps_sdiff_orbitOf ho hmaps hper hy)
      (fun z hz => hper z (Finset.mem_sdiff.mp hz).1)
    have h2 := Finset.card_sdiff_add_card_eq_card hsub
    rw [← h2, hcard]
    exact Nat.dvd_add h1 dvd_rfl

/-- If moreover `#s = o`, then `s` is the orbit of each of its points. -/
theorem eq_orbitOf_of_card {s : Finset α} (hmaps : ∀ y ∈ s, f y ∈ s)
    (hper : ∀ y ∈ s, ∀ k, f^[k] y = y ↔ o ∣ k) (hcard : s.card = o) {y : α} (hy : y ∈ s) :
    s = orbitOf f o y := by
  obtain ⟨hsub, hc⟩ := orbitOf_sub_card hmaps hper hy
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])).symm

end Paper57.Stage2.Global
