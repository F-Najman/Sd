import Paper57.Stage3.Nonstrange.Cert

/-!
# Paper 57, Stage 3 (track E): lifting linear independence from `𝔽_q` to characteristic `0`

The first sentence of the proof of `lem:nonstrange` (`Overleaf manuscript/sections/04_global.tex:144`):
"The space `V` and the action of `T₂` are the reductions of their analogues over the ring of integers
of `ℚ(χ)` localized at a prime above `q`, so the corresponding vectors in characteristic `0` are
linearly independent as well."

Proved here in matrix form, with no inputs: let `R` be a commutative ring with ring homomorphisms
`ρ : R → K₁` and an *injective* `ι : R → K₂` to fields, `A` a `k × k` matrix and `v` a vector over `R`
(the integral model of `T` and `e'` in a basis of the cuspidal lattice). If the Krylov vectors of the
reductions `(A.map ρ, ρ ∘ v)` are linearly independent over `K₁`, then those of `(A.map ι, ι ∘ v)` are
linearly independent over `K₂` (`linearIndependent_krylov_lift`). Proof: the determinant of the
integral Krylov matrix maps to the determinants of both, and is non-zero since its reduction is.
The transport along linear maps intertwining `T` (`krylov_map`) gives the form used in `Inputs.lean`.
-/

namespace Paper57.Stage3.Nonstrange

open Module Matrix

/-- The Krylov vectors of the matrix `A` acting on column vectors. -/
def krylovM {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (v : Fin k → R) :
    Fin k → Fin k → R := fun i => (A ^ (i : ℕ)) *ᵥ v

theorem krylovM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (v : Fin k → R) :
    krylovM (A.map f) (f ∘ v) = fun i j => f (krylovM A v i j) := by
  funext i j
  simp only [krylovM]
  rw [RingHom.map_mulVec, Matrix.map_pow]

/-- **Lifting.** Linear independence of the reduced Krylov vectors implies linear independence of the
Krylov vectors over any field into which `R` embeds. -/
theorem linearIndependent_krylov_lift {R K₁ K₂ : Type*} [CommRing R] [Field K₁] [Field K₂]
    (ρ : R →+* K₁) (ι : R →+* K₂) (hι : Function.Injective ι) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (v : Fin k → R)
    (h : LinearIndependent K₁ (krylovM (A.map ρ) (ρ ∘ v))) :
    LinearIndependent K₂ (krylovM (A.map ι) (ι ∘ v)) := by
  let M : Matrix (Fin k) (Fin k) R := Matrix.of (krylovM A v)
  have hρ : LinearIndependent K₁ (M.map ρ).row := by
    convert h using 1
    rw [krylovM_map]; rfl
  have hdet : ρ M.det ≠ 0 := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      at hρ
    rw [RingHom.map_det]; exact hρ
  have hM : M.det ≠ 0 := fun h0 => hdet (by rw [h0, map_zero])
  have hι' : ι M.det ≠ 0 := fun h0 => hM (hι (by rw [h0, map_zero]))
  have : LinearIndependent K₂ (M.map ι).row := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [RingHom.map_det] at hι'; exact hι'
  convert this using 1
  rw [krylovM_map]; rfl

/-- Krylov vectors are transported by a linear map intertwining the operators. -/
theorem krylov_map {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (j : V →ₗ[K] W) {S : Module.End K V} {T : Module.End K W}
    (hj : ∀ x, T (j x) = j (S x)) (e : V) (i : ℕ) : (T ^ i) (j e) = j ((S ^ i) e) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hj, pow_succ', mul_apply_eq_comp]

/-- `(A^i) *ᵥ v` is the `i`-th power of `toLin' A` applied to `v`. -/
theorem krylovM_eq {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (v : Fin k → R) (i : Fin k) : krylovM A v i = (Matrix.toLin' A ^ (i : ℕ)) v := by
  rw [krylovM, ← Matrix.toLin'_pow, Matrix.toLin'_apply]

end Paper57.Stage3.Nonstrange
