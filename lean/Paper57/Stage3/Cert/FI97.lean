import Paper57.Stage3.Cert.FI97Cert0
import Paper57.Stage3.Cert.FI97Cert1
import Paper57.Stage3.Cert.FI97Cert2
import Paper57.Stage3.Cert.FI97Cert3

/-!
# Paper 57, Stage 3, track C: the formal immersion at `(20, 97)`, kernel-checked

`fi97`: for every multiplicity vector `m` of degree `20` on the `8` rational cusps of `X_H`
(`p = 97`, `#H = 6`), the jets of `t = κ₅(T₅)(T₃ - 3 - ⟨3⟩)` at `∑ m_k c_k` are linearly independent
over `𝔽₂` (`F97.Indep m`). This is the computation of `degree20/check_fi.py` for `N = 97`
(`degree20/check_fi.log` line 4), proved from the certificates of `FI97Cert{0..3}.lean` and the
reduction of `FI97Basic.lean`; no record is used.
-/

namespace Paper57.Stage3.Cert.F97

theorem jobs_length : jobs.length = 410 := by decide +kernel

theorem mem_chunk {α : Type*} (l : List α) (a n i : ℕ) (hi : i < l.length) (h1 : a ≤ i)
    (h2 : i < a + n) : l[i] ∈ (l.drop a).take n := by
  have hlen : i - a < ((l.drop a).take n).length := by simp; omega
  have : ((l.drop a).take n)[i - a] = l[i] := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [← this]; exact List.getElem_mem _

theorem jobs_ok : ∀ j ∈ jobs, ∃ c, jobOK j c = true := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hl := jobs_length
  rcases (show i < 103 ∨ (103 ≤ i ∧ i < 206) ∨ (206 ≤ i ∧ i < 309) ∨ (309 ≤ i ∧ i < 412) by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact checkJobs_spec _ _ check0 _ (mem_chunk jobs 0 103 i hi (Nat.zero_le _) (by omega))
  · exact checkJobs_spec _ _ check1 _ (mem_chunk jobs 103 103 i hi h1 (by omega))
  · exact checkJobs_spec _ _ check2 _ (mem_chunk jobs 206 103 i hi h1 (by omega))
  · exact checkJobs_spec _ _ check3 _ (mem_chunk jobs 309 103 i hi h1 (by omega))

/-- **The formal-immersion criterion at every `∑ m_k c_k` of degree `20`** (`X_H`, `p = 97`). -/
theorem fi97 (m : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 8, m k = 20) : Indep m := by
  obtain ⟨j, hj, hle⟩ := cover m hdeg
  obtain ⟨c, hc⟩ := jobs_ok j hj
  exact (indep_of_jobOK hc).mono fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 (hle _ hq.1)⟩

end Paper57.Stage3.Cert.F97
