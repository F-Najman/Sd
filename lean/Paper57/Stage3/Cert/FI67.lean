import Paper57.Stage3.Cert.FI67Cert0
import Paper57.Stage3.Cert.FI67Cert1
import Paper57.Stage3.Cert.FI67Cert2
import Paper57.Stage3.Cert.FI67Cert3

/-!
# Paper 57, Stage 3, track C: the formal immersion at `(21, 67)`, kernel-checked

`fi67`: for every multiplicity vector `m` of degree `21` on the `11` rational cusps of `X_H`
(`p = 67`, `#H = 3`), the (projected) jets of the six maps `t` at `∑ m_k c_k` are linearly
independent over `𝔽₂` (`F67.Indep m`). This is the computation of `degree21/formal_immersion.json`
for `N = 67`, proved from the certificates of `FI67Cert{0..3}.lean` and the reduction of
`FI67Basic.lean` (shapes, sorting, rotation); no record is used.
-/

namespace Paper57.Stage3.Cert.F67

theorem jobs_length : jobs.length = 1495 := by decide +kernel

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
  rcases (show i < 374 ∨ (374 ≤ i ∧ i < 748) ∨ (748 ≤ i ∧ i < 1122) ∨ (1122 ≤ i ∧ i < 1496) by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact checkJobs_spec _ _ check0 _ (mem_chunk jobs 0 374 i hi (Nat.zero_le _) (by omega))
  · exact checkJobs_spec _ _ check1 _ (mem_chunk jobs 374 374 i hi h1 (by omega))
  · exact checkJobs_spec _ _ check2 _ (mem_chunk jobs 748 374 i hi h1 (by omega))
  · exact checkJobs_spec _ _ check3 _ (mem_chunk jobs 1122 374 i hi h1 (by omega))

/-- **The formal-immersion criterion at every `∑ m_k c_k` of degree `21`** (`X_H`, `p = 67`). -/
theorem fi67 (m : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 11, m k = 21) : Indep m := by
  obtain ⟨s, hs, a, hlen, h3, h0, h1, h2, hle⟩ := cover m hdeg
  obtain ⟨r, hr, hjob⟩ := normalize hs hlen h3 h0 h1 h2
  obtain ⟨c, hc⟩ := jobs_ok _ hjob
  have hI' : Indep (rot^[11 - r] (profJ (s, a))) := by
    refine indep_congr (fun k hk => ?_) (indep_of_jobOK hc)
    rw [rot_iterate _ _ _ hk, profJ_rotate hlen r k hk]
    congr 1
    omega
  exact (indep_of_rot_iterate (11 - r) hI').mono
    fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 (hle _ hq.1)⟩

end Paper57.Stage3.Cert.F67
