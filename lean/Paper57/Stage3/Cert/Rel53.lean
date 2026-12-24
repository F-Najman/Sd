import Paper57.Stage3.Cert.Rel53Cert0
import Paper57.Stage3.Cert.Rel53Cert1
import Paper57.Stage3.Cert.Rel53Cert2

/-!
# Paper 57, Stage 3, track C: the rank conditions of `prop:53`, kernel-checked

`cotKer_orb`, `cotKer_ss`: for every rational cuspidal part `r` of degree `8` on the `26` rational
cusps of `X₁(53)_{𝔽₂}`, every relation among the explicit cotangent vectors of
`t = (⟨10⟩ - 1)A₃` at the positions of `x̄ = orb i + R̄` (resp. `x̄ = SS₁₃ + R̄`) is `0` or the fibre
relation `fib i 0` (resp. the kernel vector `psi` of `B`). These are the computations of
`degree21/verify53_q3.py` (`verify53_q3.log` lines 2–3, case `C_21` restricted to the divisors with a
full orbit, and case `SS_13 + C_8`), proved from the certificates of `Rel53Cert{0,1,2}.lean` and the
reduction of `Rel53Basic.lean`; no record is used.
-/

namespace Paper57.Stage3.Cert.R53

/-- The rank condition at `orb i + R̄` for every `R̄` of degree `8` (`i = 0`: even cusps, `i = 1`:
odd cusps). -/
theorem cotKer_orb {i : ℕ} (hi : i < 2) (r : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 26, r k = 8) :
    CotKer i r := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact cotKer_all (by norm_num) certs0 check0 r hdeg
  · exact cotKer_all (by norm_num) certs1 check1 r hdeg

/-- The rank condition at `SS₁₃ + R̄` for every `R̄` of degree `8`. -/
theorem cotKer_ss (r : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 26, r k = 8) : CotKer 2 r :=
  cotKer_all (by norm_num) certs2 check2 r hdeg

end Paper57.Stage3.Cert.R53
