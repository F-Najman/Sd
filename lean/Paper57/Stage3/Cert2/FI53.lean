import Paper57.Stage3.Cert2.FI53Jobs
import Paper57.Stage3.Cert2.FI53L7

/-!
# Paper 57, Stage 3, track G: the formal immersion at `53` without a full orbit, kernel-checked

* `G53.fi53`: for every `m` of degree `21` on the `26` rational cusps of `X₁(53)_{𝔽₂}` with a zero in each
  parity class (no full orbit of `⟨10⟩`), the jets of `t = (⟨10⟩ - 1)A₃` at `∑ m_k c_k` are linearly
  independent over `𝔽₂` (`G53.Indep m`); the case `C_21` of `degree21/verify53_q3.py` (`verify53_q3.log`
  line 3), proved from the certificates of `FI53Cert{0..89}.lean` (`G53.jobs_ok`), the reduction
  `G53.indep_of_jobOK` (`FI53Basic.lean`) and the cover `G53.fi53_of` (`FI53Main.lean`); no record is used.
* `fi53L7_of : Ident53G FD orb cusp → FI53L7 FD orb`: the Stage 2 record `FI53L7` ((F)) from the (M)
  identification `Ident53G` (`FI53L7.lean`) and `G53.fi53`.
-/

namespace Paper57.Stage3.Cert2

/-- **The formal-immersion criterion at `53` (case `C_21`)**, kernel-checked. -/
theorem G53.fi53 (m : ℕ → ℕ) (hsum : ∑ k ∈ Finset.range 26, m k = 21)
    (he : ∃ k < 26, k % 2 = 0 ∧ m k = 0) (ho : ∃ k < 26, k % 2 = 1 ∧ m k = 0) : G53.Indep m :=
  G53.fi53_of G53.jobs_ok m hsum he ho

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.Rel Paper57.Stage2.FI in
/-- **`FI53L7` from the (M) identification `Ident53G` and the kernel theorem `G53.fi53`.** Replaces the (F)
field `fi53 : FI53L7 FD orb` of `FIInputs10` (Stage 2: `FIInputs7`, `FIInputs9`). -/
theorem fi53L7_of {X : X1Model} {F : F2Model} {FD : FIData X F} {orb : Bool → Multiset (F.Pt 53)}
    {cusp : Fin 26 → F.Pt 53} (I : Ident53G FD orb cusp) : FI53L7 FD orb :=
  fi53L7_of' G53.jobs_ok I

end Paper57.Stage3.Cert2
