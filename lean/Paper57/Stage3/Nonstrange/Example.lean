import Paper57.Stage3.Nonstrange.Cert

/-!
# Paper 57, Stage 3 (track E): a sanity example for the certificate step

The hypotheses of `linearIndependent_krylov_of_padeCert` are satisfiable: for `T = [[0,1],[1,1]]` on `ℚ²`,
`e = (0,1)` and `λ(x) = x₀`, the sequence `λ(T^i e) = 0, 1, 1, 2` (Fibonacci) has the certificate
`ψ = 1 - x - x²`, `φ = x` with `k = 2` (`ψ · (x + x² + 2x³) - x = x⁴(-3 - 2x)`, `(1 + x) φ + ψ = 1`), so
`e, T e` are linearly independent (`fib_independent`). This is a test of the statement, not an input.
-/

namespace Paper57.Stage3.Nonstrange.Example

open Polynomial Matrix Paper57.Stage3.Nonstrange

/-- The Fibonacci matrix. -/
def M : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 1]

/-- The start vector. -/
def e0 : Fin 2 → ℚ := ![0, 1]

/-- The functional `x ↦ x₀`. -/
def lam : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0

theorem seq_vals : lam ((Matrix.toLin' M ^ 0) e0) = 0 ∧ lam ((Matrix.toLin' M ^ 1) e0) = 1 ∧
    lam ((Matrix.toLin' M ^ 2) e0) = 1 ∧ lam ((Matrix.toLin' M ^ 3) e0) = 2 := by
  simp only [← Matrix.toLin'_pow, Matrix.toLin'_apply, lam, LinearMap.proj_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [M, e0, pow_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, one_add_one_eq_two]

theorem fib_cert : PadeCert (fun i => lam ((Matrix.toLin' M ^ i) e0)) 2 X (1 - X - X ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := seq_vals
  have hdeg : (1 - X - X ^ 2 : ℚ[X]).degree = 2 := by compute_degree!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coeff_X, coeff_X_pow]
  · rw [hdeg]; rfl
  · rw [degree_X]; exact_mod_cast (show (1 : ℕ) < 2 by norm_num)
  · rw [hdeg, degree_X]; rfl
  · exact ⟨1 + X, 1, by ring⟩
  · have hS : seqPoly (fun i => lam ((Matrix.toLin' M ^ i) e0)) (2 * 2) = X + X ^ 2 + 2 * X ^ 3 := by
      simp only [seqPoly, show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_zero]
      rw [h0, h1, h2, h3]
      simp only [map_zero, map_one, zero_mul, zero_add, one_mul, pow_one, map_ofNat]
    rw [hS]
    exact ⟨-3 - 2 * X, by ring⟩

/-- `e₀, T e₀` are linearly independent, from the certificate. -/
theorem fib_independent : LinearIndependent ℚ (krylov (Matrix.toLin' M) e0 2) :=
  linearIndependent_krylov_of_padeCert lam fib_cert

end Paper57.Stage3.Nonstrange.Example
