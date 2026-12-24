import Paper57.Stage3.Cert.GF2
import Paper57.Stage3.Cert.Data97

/-!
# Paper 57, Stage 3, track C: the formal immersion at `(20, 97)`, statement and reduction

Manuscript `Overleaf manuscript` d0a14d8, `sections/05_local.tex`, `prop:cusps` at `p = 97` (`lem:fi`
on `X_H`, `#H = 6`); archive `degree20/check_fi.log` line 4 (`N=97 degree=20 status=PASS
rank_cap6=45`). Data: `Data97.lean`.

**Positions** `(k, j)`, `k < 8`, `j < 20`: the jet of order `j` at the rational cusp `c_k` of `X_H`;
`vec (k, j)` is the matrix `t ⟨5⟩^k T_(j+1)` modulo `2` (a bitmask). For a multiplicity vector
`m` (on `k < 8`), `XSet m` are the positions of `∑ m_k c_k`.

**Statement** (`Indep m`): the vectors at `XSet m` are linearly independent over `𝔽₂` (the
criterion of `lem:fi` for `f_{t,∑ m}` at `∑ m_k c_k`).

**Reduction** (no enumeration of the `888030` vectors of degree `20`): `12` shapes (multiplicity
profiles with at most three values, in increasing order `sasc s`); `coverCheck` (kernel): every
non-decreasing list of `8` naturals with sum `20` (the generator `pa`, complete by `mem_pa`) is below
one of the shapes; every arrangement of a shape on the `8` cusps is a job (`jobs`: the class
assignments `a ∈ allV 8` with the class sizes of the shape), and its profile is certified independent
(`FI97Cert{0..3}.lean`). For `m` of degree `20`, sorting `m` (`Tuple.sort`) gives a partition, hence a
shape above it, and transporting the shape back gives a job whose profile is `≥ m` (`cover`).
-/

namespace Paper57.Stage3.Cert.F97

open Paper57.Stage3.Cert

/-- The jet (bitmask) at a position. -/
def vec (q : ℕ × ℕ) : ℕ := (cols97.getD q.1 []).getD q.2 0

/-- The jet at a position, in `𝔽₂^(ℕ)`. -/
def v (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (vec q)

/-- The positions of `∑_{k<8} m_k c_k`. -/
def XSet (m : ℕ → ℕ) : Set (ℕ × ℕ) := {q | q.1 < 8 ∧ q.2 < m q.1}

/-- **The criterion of `lem:fi`** at `∑ m_k c_k`: the jets at its positions are independent. -/
def Indep (m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) v (XSet m)

/-! ### Shapes and jobs -/

/-- The shapes `(n₀, n₁, v₀, v₁, v₂)`: in increasing order, `n₀` entries `v₀`, `n₁` entries `v₁`,
the remaining `8 - n₀ - n₁` entries `v₂`. -/
def shapes : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7, 0, 3, 3, 14), (1, 7, 1, 6, 6), (6, 0, 3, 3, 9), (7, 0, 2, 2, 20), (6, 0, 2, 2, 13),
   (5, 0, 2, 2, 9), (7, 0, 3, 3, 17), (1, 6, 0, 5, 12), (6, 0, 1, 1, 16), (6, 1, 3, 7, 14),
   (5, 0, 0, 0, 10), (4, 0, 0, 0, 7)]

/-- Shape `s`. -/
def shp (s : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := shapes.getD s (0, 0, 0, 0, 0)

/-- The value of class `c` in shape `s`. -/
def sval (s c : ℕ) : ℕ :=
  if c = 0 then (shp s).2.2.1 else if c = 1 then (shp s).2.2.2.1 else (shp s).2.2.2.2

/-- The class of the `k`-th entry (in increasing order) of shape `s`. -/
def scls (s k : ℕ) : ℕ := if k < (shp s).1 then 0 else if k < (shp s).1 + (shp s).2.1 then 1 else 2

/-- The `k`-th entry of shape `s` in increasing order. -/
def sasc (s k : ℕ) : ℕ := sval s (scls s k)

/-- All lists of length `n` with entries in `{0, 1, 2}`. -/
def allV : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (allV n).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]

/-- The jobs: shape `s` and a class assignment `a` of the `8` cusps with the class sizes of `s`. -/
def jobs : List (ℕ × List ℕ) :=
  (List.range 12).flatMap fun s =>
    ((allV 8).filter fun a => a.count 0 == (shp s).1 && a.count 1 == (shp s).2.1).map fun a => (s, a)

/-- The profile of a job: cusp `i` gets the value of its class. -/
def profJ (j : ℕ × List ℕ) : ℕ → ℕ := fun i => sval j.1 (j.2.getD i 0)

/-- The positions of a profile, as a list. -/
def posList (p : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun k => (List.range (p k)).map fun j => (k, j)

/-- The certificate check of one job. -/
def jobOK (j : ℕ × List ℕ) (cert : List (ℕ × ℕ)) : Bool := checkIndep ((posList (profJ j)).map vec) cert

/-- The certificate checks of a list of jobs. -/
def checkJobs : List (ℕ × List ℕ) → List (List (ℕ × ℕ)) → Bool
  | [], _ => true
  | j :: js, c :: cs => jobOK j c && checkJobs js cs
  | _ :: _, [] => false

theorem checkJobs_spec : ∀ (js : List (ℕ × List ℕ)) (cs : List (List (ℕ × ℕ))),
    checkJobs js cs = true → ∀ j ∈ js, ∃ c, jobOK j c = true := by
  intro js
  induction js with
  | nil => intro cs _ j hj; simp at hj
  | cons j js ih =>
    intro cs h j' hj'
    cases cs with
    | nil => simp [checkJobs] at h
    | cons c cs =>
      simp only [checkJobs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact ⟨c, h.1⟩
      · exact ih cs h.2 j' hj'

theorem mem_posList (p : ℕ → ℕ) (q : ℕ × ℕ) : q ∈ posList p ↔ q ∈ XSet p := by
  obtain ⟨k, j⟩ := q
  simp only [posList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, XSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k', hk', j', hj', rfl, rfl⟩; exact ⟨hk', hj'⟩
  · rintro ⟨hk, hj⟩; exact ⟨k, hk, j, hj, rfl, rfl⟩

theorem indep_of_jobOK {j : ℕ × List ℕ} {c : List (ℕ × ℕ)} (h : jobOK j c = true) :
    Indep (profJ j) := by
  have := linearIndepOn_of_check vec (posList (profJ j)) c h
  have e : {q | q ∈ posList (profJ j)} = XSet (profJ j) := by
    ext q; simp [mem_posList]
  rw [e] at this
  exact this

/-! ### Partitions -/

/-- The non-decreasing lists of length `k` with entries `≥ lo` and sum `n`. -/
def pa : ℕ → ℕ → ℕ → List (List ℕ)
  | n, 0, _ => if n = 0 then [[]] else []
  | n, k + 1, lo => (List.range' lo (n + 1 - lo)).flatMap fun a => (pa (n - a) k a).map (a :: ·)

theorem mem_pa : ∀ (k : ℕ) (l : List ℕ) (n lo : ℕ), l.length = k → l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, lo ≤ x) → l.sum = n → l ∈ pa n k lo := by
  intro k
  induction k with
  | zero =>
    intro l n lo hl _ _ hs
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp only [List.sum_nil] at hs
    subst hs
    simp [pa]
  | succ k ih =>
    intro l n lo hl hp hlo hs
    cases l with
    | nil => simp at hl
    | cons a r =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.pairwise_cons] at hp
      simp only [List.sum_cons] at hs
      have ha : lo ≤ a := hlo a (by simp)
      simp only [pa, List.mem_flatMap, List.mem_range', List.mem_map]
      refine ⟨a, ⟨a - lo, by omega, by omega⟩, r, ?_, rfl⟩
      exact ih r (n - a) a hl hp.2 (fun x hx => hp.1 x hx) (by omega)

/-- Pointwise `≤` of two lists. -/
def leL : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: l, b :: l' => decide (a ≤ b) && leL l l'
  | _ :: _, [] => false

theorem leL_spec : ∀ (l l' : List ℕ), leL l l' = true → ∀ i < l.length, l.getD i 0 ≤ l'.getD i 0 := by
  intro l
  induction l with
  | nil => intro l' _ i hi; simp at hi
  | cons a l ih =>
    intro l' h i hi
    cases l' with
    | nil => simp [leL] at h
    | cons b l' =>
      simp only [leL, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases i with _ | i
      · simpa using h.1
      · simpa using ih l' h.2 i (by simpa using hi)

/-- **Cover check** (kernel): every partition of `20` into `8` non-decreasing parts is below a shape. -/
def coverCheck : Bool :=
  (pa 20 8 0).all fun l => (List.range 12).any fun s => leL l ((List.range 8).map (sasc s))

theorem coverCheck_true : coverCheck = true := by decide +kernel

/-- Facts on the shapes (kernel). -/
def shapeCheck : Bool :=
  (List.range 12).all fun s =>
    ((List.range 8).map (scls s)).count 0 == (shp s).1 &&
      ((List.range 8).map (scls s)).count 1 == (shp s).2.1

theorem shapeCheck_true : shapeCheck = true := by decide

theorem mem_allV : ∀ (n : ℕ) (a : List ℕ), a.length = n → (∀ x ∈ a, x < 3) → a ∈ allV n := by
  intro n
  induction n with
  | zero => intro a ha _; rw [List.length_eq_zero_iff] at ha; subst ha; simp [allV]
  | succ n ih =>
    intro a ha h3
    cases a with
    | nil => simp at ha
    | cons x a =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha
      simp only [allV, List.mem_flatMap]
      refine ⟨a, ih a ha (fun y hy => h3 y (by simp [hy])), ?_⟩
      have := h3 x (by simp)
      interval_cases x <;> simp

theorem scls_lt (s k : ℕ) : scls s k < 3 := by
  unfold scls; split_ifs <;> omega

/-- **Cover**: every `m` of degree `20` on the `8` cusps is below the profile of a job. -/
theorem cover (m : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 8, m k = 20) :
    ∃ j ∈ jobs, ∀ k < 8, m k ≤ profJ j k := by
  set f : Fin 8 → ℕ := fun i => m i with hf
  set σ := Tuple.sort f with hσ
  set g : Fin 8 → ℕ := f ∘ σ with hg
  have hmono : Monotone g := Tuple.monotone_sort f
  have hsum : (List.ofFn g).sum = 20 := by
    rw [List.sum_ofFn, hg]
    show ∑ i, f (σ i) = 20
    rw [Equiv.sum_comp σ f, hf, Fin.sum_univ_eq_sum_range (fun i => m i) 8]
    exact hdeg
  have hpa : List.ofFn g ∈ pa 20 8 0 := by
    refine mem_pa 8 _ 20 0 (by simp) ?_ (fun _ _ => Nat.zero_le _) hsum
    rw [List.pairwise_ofFn]
    intro i j hij; exact hmono hij.le
  have hc := coverCheck_true
  simp only [coverCheck, List.all_eq_true, List.any_eq_true, List.mem_range] at hc
  obtain ⟨s, hs, hle⟩ := hc _ hpa
  have hle' : ∀ i : Fin 8, g i ≤ sasc s i := by
    intro i
    have := leL_spec _ _ hle i (by simp)
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
      List.getElem_map, List.getElem_range] at this
    exact this
  set a : List ℕ := List.ofFn fun i : Fin 8 => scls s (σ.symm i) with ha
  refine ⟨(s, a), ?_, ?_⟩
  · -- membership in `jobs`
    have hsc := shapeCheck_true
    simp only [shapeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsc
    obtain ⟨h0, h1⟩ := hsc s hs
    have hperm : a.Perm ((List.range 8).map (scls s)) := by
      have e : (List.range 8).map (scls s) = List.ofFn fun i : Fin 8 => scls s i := by
        apply List.ext_getElem (by simp)
        intro n h1 h2
        rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [e, ha]
      exact Equiv.Perm.ofFn_comp_perm σ.symm (fun i : Fin 8 => scls s i)
    simp only [jobs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
    refine ⟨s, hs, a, ⟨⟨mem_allV 8 a (by simp [ha]) ?_, ?_, ?_⟩, rfl, rfl⟩⟩
    · intro x hx
      rw [ha, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact scls_lt _ _
    · rw [hperm.count_eq, h0]
    · rw [hperm.count_eq, h1]
  · intro k hk
    have hk' : (⟨k, hk⟩ : Fin 8) = σ (σ.symm ⟨k, hk⟩) := by simp
    have e1 : m k = g (σ.symm ⟨k, hk⟩) := by
      simp only [hg, Function.comp, ← hk', hf]
    have e2 : profJ (s, a) k = sasc s (σ.symm ⟨k, hk⟩) := by
      show sval s (a.getD k 0) = _
      rw [ha, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
      rfl
    rw [e1, e2]
    exact hle' _

end Paper57.Stage3.Cert.F97
