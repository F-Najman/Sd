import Paper57.Stage3.Cert.FI97Basic
import Paper57.Stage3.Cert3.Data61s

/-!
# Paper 57, Stage 3, track I: the formal immersion at `(22, 61)`, statement and reduction

Manuscript `Overleaf manuscript` d0a14d8, `prop:cusps` at `(d, p) = (22, 61)` by `lem:fi` b) on `X₁(61)`;
archive `degree22/check_relative_all.log` line 12 (`S22_RELATIVE_CASE_FINISHED full_cusps61_sharp PASS
31060`). Data: `Data61s.lean` (the jets `w_(k,j)` of the `12` sharp operators at the `30` rational cusps
`c_k = ⟨r⟩^k c₀`, restricted to `120` rows).

**Statement.** `Indep m`: the jets at the positions `(k, j)`, `k < 30`, `j < m_k`, of `∑ m_k c_k` are
linearly independent over `𝔽₂`.

**Reduction** (no enumeration of the multiplicity vectors; follows the analysis of track C, notes
`notes/stage3/C.md` §6):
* *Rotation.* `phi` (the linear map with images `RT`) maps the jet at `(k, j)` to the jet at
  `(k + 1 mod 30, j)` (`rotCheck`, kernel), so independence at the rotated profile implies independence
  (`indep_of_rot`; only linearity of `phi` is used).
* *Low orders.* A degree-`22` divisor misses a cusp `c`; the `87` jets of order `< 3` at the other cusps are
  independent (`LowSet c`, certificates in `FI61sLow.lean`).
* *Filtration by `V₃`.* `π` (images `PT`) is a linear map vanishing on the jets of order `< 3` (`piCheck`,
  `lowZero`: `π w_(k,j) = u_(k,j)` and `u_(k,j) = 0` for `j < 3`). If the low jets are independent and the
  `π`-images of the jets of order `≥ 3` are independent, all jets are independent
  (`indep_split`, from `LinearIndepOn.union_of_quotient`).
* *High orders: shapes.* The jets of order `≥ 3` live at the at most `5` cusps with `m_k ≥ 4`. `13` shapes
  (profiles with three values, the lowest `3`) cover every partition of `22` into `30` parts (`coverCheck`,
  kernel, over the `1002` partitions); every arrangement of a shape with a top value at `c₀` (`jobs`,
  `48547` of them) has independent `π`-images of its jets of order `≥ 3` (`jobOK`, certificates in
  `FI61sCert*.lean`); the other arrangements follow by rotation.

The shape/arrangement machinery (`arr`, `mem_arr`, `cover`, `normalize`, `profJ_rotate`) is that of track C
(`Cert/FI61Basic.lean`), with `30` cusps and degree `22`; `F97.pa`, `F97.leL` are imported from
`Cert/FI97Basic.lean`.
-/

namespace Paper57.Stage3.Cert3.I61

open Paper57.Stage3.Cert

/-! ### Data access -/

/-- The jet (restricted to the `120` rows, a bitmask) at a position. -/
def vec (q : ℕ × ℕ) : ℕ :=
  if q.1 < 30 ∧ q.2 < 22 then (WT >>> (120 * (22 * q.1 + q.2))) % 2 ^ 120 else 0

/-- The image under `π` of the jet at a position (`33`-bit mask). -/
def uvec (q : ℕ × ℕ) : ℕ :=
  if q.1 < 30 ∧ q.2 < 22 then (UT >>> (33 * (22 * q.1 + q.2))) % 2 ^ 33 else 0

/-- The image of `e_l` under the rotation `φ`. -/
def rimg (l : ℕ) : ℕ := (RT >>> (120 * l)) % 2 ^ 120

/-- The image of `e_l` under `π`. -/
def pimg (l : ℕ) : ℕ := (PT >>> (33 * l)) % 2 ^ 33

/-- The jet at a position, in `𝔽₂^(ℕ)`. -/
def v (q : ℕ × ℕ) : ℕ → ZMod 2 := bv (vec q)

/-- The positions of `∑_{k<30} m_k c_k`. -/
def XSet (m : ℕ → ℕ) : Set (ℕ × ℕ) := {q | q.1 < 30 ∧ q.2 < m q.1}

/-- **The criterion of `lem:fi`** at `∑ m_k c_k`: the jets at its positions are independent. -/
def Indep (m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) v (XSet m)

/-! ### Linear maps given by the images of the unit vectors -/

/-- The image of the bitmask `x` (bits `< n`) under the map `e_l ↦ img l`. -/
def linF (img : ℕ → ℕ) (n x : ℕ) : ℕ := xorRange (fun l => if x.testBit l then img l else 0) n

/-- The same map, linear on `𝔽₂^(ℕ)`. -/
noncomputable def linL (img : ℕ → ℕ) (n : ℕ) : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun f := ∑ l ∈ Finset.range n, f l • bv (img l)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem linL_bv (img : ℕ → ℕ) (n x : ℕ) : linL img n (bv x) = bv (linF img n x) := by
  show ∑ l ∈ Finset.range n, bv x l • bv (img l) = _
  rw [linF, bv_xorRange]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [bv]
  split_ifs <;> simp [bv_zero, bv]

theorem linF_zero (img : ℕ → ℕ) (n : ℕ) : linF img n 0 = 0 := by
  unfold linF
  have hf : (fun l => if (0 : ℕ).testBit l then img l else 0) = fun _ => 0 := by
    funext l; simp
  rw [hf]
  induction n with
  | zero => rfl
  | succ n ih => rw [xorRange, ih]; rfl

/-- The rotation `φ` on bitmasks. -/
def phi (x : ℕ) : ℕ := linF rimg 120 x

/-- `π` on bitmasks. -/
def piF (x : ℕ) : ℕ := linF pimg 120 x

/-! ### Kernel checks of the data -/

/-- The rotation of the jets (kernel): `φ` maps the jet at `(k, j)` to the jet at `(k + 1 mod 30, j)`. -/
def rotCheck : Bool :=
  (List.range 30).all fun k => (List.range 22).all fun j => phi (vec (k, j)) == vec ((k + 1) % 30, j)

theorem rotCheck_true : rotCheck = true := by decide +kernel

/-- `π` of the jets (kernel): `π w_(k,j) = u_(k,j)`. -/
def piCheck : Bool :=
  (List.range 30).all fun k => (List.range 22).all fun j => piF (vec (k, j)) == uvec (k, j)

theorem piCheck_true : piCheck = true := by decide +kernel

/-- `π` kills the jets of order `< 3` (kernel): `u_(k,j) = 0` for `j < 3`. -/
def lowZero : Bool := (List.range 30).all fun k => (List.range 3).all fun j => uvec (k, j) == 0

theorem lowZero_true : lowZero = true := by decide +kernel

theorem phi_vec (k j : ℕ) (hk : k < 30) : phi (vec (k, j)) = vec ((k + 1) % 30, j) := by
  by_cases hj : j < 22
  · have h := rotCheck_true
    simp only [rotCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h k hk j hj
  · have h1 : vec (k, j) = 0 := by simp only [vec]; rw [if_neg (by omega)]
    have h2 : vec ((k + 1) % 30, j) = 0 := by simp only [vec]; rw [if_neg (by omega)]
    rw [h1, h2]; exact linF_zero _ _

theorem pi_vec (q : ℕ × ℕ) (hq : q.1 < 30) : linL pimg 120 (v q) = bv (uvec q) := by
  obtain ⟨k, j⟩ := q
  rw [v, linL_bv]
  congr 1
  by_cases hj : j < 22
  · have h := piCheck_true
    simp only [piCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h k hq j hj
  · have h1 : vec (k, j) = 0 := by simp only [vec]; rw [if_neg (by omega)]
    have h2 : uvec (k, j) = 0 := by simp only [uvec]; rw [if_neg (by omega)]
    rw [h1, h2]; exact linF_zero _ _

theorem pi_low (q : ℕ × ℕ) (hq : q.1 < 30) (hj : q.2 < 3) : linL pimg 120 (v q) = 0 := by
  rw [pi_vec q hq]
  have h := lowZero_true
  simp only [lowZero, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨k, j⟩ := q
  rw [h k hq j hj, bv_zero]

/-! ### The rotation -/

/-- The rotation of a profile: `(rot p) (k + 1) = p k`. -/
def rot (p : ℕ → ℕ) : ℕ → ℕ := fun k => p ((k + 29) % 30)

theorem phiLin_bv (x : ℕ) : linL rimg 120 (bv x) = bv (phi x) := linL_bv _ _ _

/-- **Transport along the rotation**: independence at `rot p` implies independence at `p`. -/
theorem indep_of_rot {p : ℕ → ℕ} (h : Indep (rot p)) : Indep p := by
  let sh : XSet p → XSet (rot p) := fun q => ⟨((q.1.1 + 1) % 30, q.1.2), by
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      have e : ((q.1.1 + 1) % 30 + 29) % 30 = q.1.1 := by have := q.2.1; omega
      simp only [rot, e]; exact q.2.2⟩
  have hinj : Function.Injective sh := by
    intro a b hab
    have h1 := congrArg (fun z : XSet (rot p) => z.1) hab
    simp only [sh, Prod.mk.injEq] at h1
    apply Subtype.ext
    have ha := a.2.1; have hb := b.2.1
    ext
    · omega
    · exact h1.2
  have h2 : LinearIndependent (ZMod 2) (fun q : XSet p => v (sh q).1) := h.comp sh hinj
  have h3 : (fun q : XSet p => v (sh q).1) = linL rimg 120 ∘ fun q : XSet p => v q.1 := by
    funext q
    simp only [Function.comp, v, phiLin_bv, sh]
    rw [phi_vec _ _ q.2.1]
  rw [h3] at h2
  exact LinearIndependent.of_comp _ h2

theorem rot_iterate (p : ℕ → ℕ) (t k : ℕ) (hk : k < 30) :
    (rot^[t] p) k = p ((k + 29 * t) % 30) := by
  induction t generalizing p with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [rot]
    congr 1
    omega

theorem indep_of_rot_iterate {p : ℕ → ℕ} (t : ℕ) (h : Indep (rot^[t] p)) : Indep p := by
  induction t generalizing p with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    exact indep_of_rot (ih h)

theorem indep_congr {p p' : ℕ → ℕ} (h : ∀ k < 30, p k = p' k) (hp : Indep p) : Indep p' := by
  have e : XSet p = XSet p' := by
    ext q; simp only [XSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h _ h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h _ h1]; exact h2⟩
  unfold Indep; rw [← e]; exact hp

/-! ### The low orders -/

/-- The positions of order `< 3` at the cusps other than `c`, as a list. -/
def lowPos (c : ℕ) : List (ℕ × ℕ) :=
  ((List.range 30).filter (fun k => k ≠ c)).flatMap fun k => (List.range 3).map fun j => (k, j)

/-- The positions of order `< 3` at the cusps other than `c`. -/
def LowSet (c : ℕ) : Set (ℕ × ℕ) := {q | q.1 < 30 ∧ q.1 ≠ c ∧ q.2 < 3}

theorem mem_lowPos (c : ℕ) (q : ℕ × ℕ) : q ∈ lowPos c ↔ q ∈ LowSet c := by
  obtain ⟨k, j⟩ := q
  simp only [lowPos, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Prod.mk.injEq, LowSet, Set.mem_setOf_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨k', ⟨hk', hc⟩, j', hj', rfl, rfl⟩; exact ⟨hk', hc, hj'⟩
  · rintro ⟨hk, hc, hj⟩; exact ⟨k, ⟨hk, hc⟩, j, hj, rfl, rfl⟩

/-- The certificate checks of the `30` low sets. -/
def lowCheck (certs : List (List (ℕ × ℕ))) : Bool :=
  (List.range 30).all fun c => checkIndep ((lowPos c).map vec) (certs.getD c [])

theorem low_indep_of_check (certs : List (List (ℕ × ℕ))) (h : lowCheck certs = true) (c : ℕ)
    (hc : c < 30) : LinearIndepOn (ZMod 2) v (LowSet c) := by
  simp only [lowCheck, List.all_eq_true, List.mem_range] at h
  have := linearIndepOn_of_check vec (lowPos c) (certs.getD c []) (h c hc)
  have e : {q | q ∈ lowPos c} = LowSet c := by
    ext q; simp [mem_lowPos]
  rw [e] at this
  exact this

/-! ### The high orders -/

/-- The positions of order `≥ 3` of a profile, as a list. -/
def posH (p : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range 30).flatMap fun k => (List.range (p k - 3)).map fun j => (k, j + 3)

/-- The positions of order `≥ 3` of a profile. -/
def HSet (p : ℕ → ℕ) : Set (ℕ × ℕ) := {q | q.1 < 30 ∧ 3 ≤ q.2 ∧ q.2 < p q.1}

theorem mem_posH (p : ℕ → ℕ) (q : ℕ × ℕ) : q ∈ posH p ↔ q ∈ HSet p := by
  obtain ⟨k, j⟩ := q
  simp only [posH, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, HSet,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨k', hk', j', hj', rfl, rfl⟩; exact ⟨hk', by omega, by omega⟩
  · rintro ⟨hk, h3, hj⟩; exact ⟨k, hk, j - 3, by omega, rfl, by omega⟩

/-! ### The splitting lemma -/

/-- If `f` is independent on `s`, a linear map `π` kills `f` on `s`, and `π ∘ f` is independent on `t`,
then `f` is independent on `s ∪ t`. -/
theorem indep_split {ι M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N]
    [Module (ZMod 2) N] {s t : Set ι} {f : ι → M} (π : M →ₗ[ZMod 2] N)
    (hs : LinearIndepOn (ZMod 2) f s) (h0 : ∀ i ∈ s, π (f i) = 0)
    (ht : LinearIndepOn (ZMod 2) (π ∘ f) t) : LinearIndepOn (ZMod 2) f (s ∪ t) := by
  apply hs.union_of_quotient
  have hle : Submodule.span (ZMod 2) (f '' s) ≤ LinearMap.ker π := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact h0 i hi
  have e : π ∘ f = ((Submodule.span (ZMod 2) (f '' s)).liftQ π hle) ∘
      ((Submodule.span (ZMod 2) (f '' s)).mkQ ∘ f) := by
    funext i; simp
  rw [e] at ht
  exact ht.of_comp _

/-- **The reduction at one multiplicity vector**: if `m` vanishes at a cusp `c` and lies below a profile
`p` whose jets of order `≥ 3` have independent `π`-images, the jets of `m` are independent. -/
theorem indep_of_parts {m p : ℕ → ℕ} {c : ℕ} (hmc : m c = 0)
    (hlow : LinearIndepOn (ZMod 2) v (LowSet c)) (hle : ∀ k < 30, m k ≤ p k)
    (hhigh : LinearIndepOn (ZMod 2) (fun q => bv (uvec q)) (HSet p)) : Indep m := by
  have e : XSet m = {q | q ∈ XSet m ∧ q.2 < 3} ∪ {q | q ∈ XSet m ∧ 3 ≤ q.2} := by
    ext q
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro h
      by_cases h3 : q.2 < 3
      · exact Or.inl ⟨h, h3⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  unfold Indep
  rw [e]
  refine indep_split (linL pimg 120) (hlow.mono ?_) ?_ ?_
  · rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    refine ⟨hq1, ?_, hq3⟩
    rintro rfl
    rw [hmc] at hq2
    exact Nat.not_lt_zero _ hq2
  · rintro q ⟨⟨hq1, _⟩, hq3⟩
    exact pi_low q hq1 hq3
  · have hsub : {q | q ∈ XSet m ∧ 3 ≤ q.2} ⊆ HSet p := by
      rintro q ⟨⟨hq1, hq2⟩, hq3⟩
      exact ⟨hq1, hq3, lt_of_lt_of_le hq2 (hle _ hq1)⟩
    refine (hhigh.mono hsub).congr ?_
    rintro q ⟨⟨hq1, _⟩, _⟩
    simp only [Function.comp]
    rw [pi_vec q hq1]

/-! ### Shapes and jobs (track C's scheme, `30` cusps) -/

/-- Shape `s`. -/
def shp (s : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := shapes61s.getD s (0, 0, 0, 0, 0)

/-- The value of class `c` in shape `s`. -/
def sval (s c : ℕ) : ℕ :=
  if c = 0 then (shp s).2.2.1 else if c = 1 then (shp s).2.2.2.1 else (shp s).2.2.2.2

/-- The class of the `k`-th entry (in increasing order) of shape `s`. -/
def scls (s k : ℕ) : ℕ := if k < (shp s).1 then 0 else if k < (shp s).1 + (shp s).2.1 then 1 else 2

/-- The `k`-th entry of shape `s` in increasing order. -/
def sasc (s k : ℕ) : ℕ := sval s (scls s k)

/-- The lists of length `n` with exactly `c₀` zeros, `c₁` ones and `c₂` twos. -/
def arr : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, c0, c1, c2 => if c0 = 0 ∧ c1 = 0 ∧ c2 = 0 then [[]] else []
  | n + 1, c0, c1, c2 =>
    (if 0 < c0 then (arr n (c0 - 1) c1 c2).map (0 :: ·) else []) ++
      (if 0 < c1 then (arr n c0 (c1 - 1) c2).map (1 :: ·) else []) ++
        (if 0 < c2 then (arr n c0 c1 (c2 - 1)).map (2 :: ·) else [])

theorem mem_arr : ∀ (a : List ℕ), (∀ x ∈ a, x < 3) →
    a ∈ arr a.length (a.count 0) (a.count 1) (a.count 2) := by
  intro a
  induction a with
  | nil => intro _; simp [arr]
  | cons x t ih =>
    intro h3
    have ht := ih (fun y hy => h3 y (by simp [hy]))
    have hx := h3 x (by simp)
    have htm : t ∈ arr t.length (t.count 0) (t.count 1) (t.count 2) := ht
    simp only [List.length_cons, arr, List.mem_append]
    interval_cases x
    · have e0 : (0 :: t).count 0 = t.count 0 + 1 := List.count_cons_self
      have e1 : (0 :: t).count 1 = t.count 1 := by simp
      have e2 : (0 :: t).count 2 = t.count 2 := by simp
      rw [e0, e1, e2, if_pos (Nat.succ_pos _)]
      left; left
      exact List.mem_map.mpr ⟨t, by simpa using htm, rfl⟩
    · have e0 : (1 :: t).count 0 = t.count 0 := by simp
      have e1 : (1 :: t).count 1 = t.count 1 + 1 := List.count_cons_self
      have e2 : (1 :: t).count 2 = t.count 2 := by simp
      rw [e0, e1, e2, if_pos (Nat.succ_pos _)]
      left; right
      exact List.mem_map.mpr ⟨t, by simpa using htm, rfl⟩
    · have e0 : (2 :: t).count 0 = t.count 0 := by simp
      have e1 : (2 :: t).count 1 = t.count 1 := by simp
      have e2 : (2 :: t).count 2 = t.count 2 + 1 := List.count_cons_self
      rw [e0, e1, e2, if_pos (Nat.succ_pos _)]
      right
      exact List.mem_map.mpr ⟨t, by simpa using htm, rfl⟩

/-- The class sizes of the cusps `c₁, …, c₂₉` in an arrangement of shape `s` with a top value at `c₀`. -/
def cnt (s : ℕ) : ℕ × ℕ × ℕ := ((shp s).1, (shp s).2.1, 30 - (shp s).1 - (shp s).2.1 - 1)

/-- The prefix length used to split the arrangements of shape `s` into blocks. -/
def Lp (s : ℕ) : ℕ := prefLen61s.getD s 0

/-- The class counts `(p₀, p₁, p₂)` of a prefix of length `Lp s` compatible with shape `s`. -/
def triples (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (Lp s + 1)).flatMap fun p0 => (List.range (Lp s + 1 - p0)).map fun p1 =>
    (p0, p1, Lp s - p0 - p1)).filter fun t =>
      decide (t.1 ≤ (cnt s).1) && decide (t.2.1 ≤ (cnt s).2.1) && decide (t.2.2 ≤ (cnt s).2.2)

/-- The blocks: a shape `s` and a prefix `P` (classes of `c₁, …, c_(Lp s)`). -/
def genPairs : List (ℕ × List ℕ) :=
  (List.range 13).flatMap fun s =>
    (triples s).flatMap fun t => (arr (Lp s) t.1 t.2.1 t.2.2).map fun P => (s, P)

/-- The jobs of a block: shape `s`, top class at `c₀`, the classes of `c₁, …` starting with `P`, and the
class sizes of `s`. -/
def jobsP (sp : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  (arr (29 - sp.2.length) ((cnt sp.1).1 - sp.2.count 0) ((cnt sp.1).2.1 - sp.2.count 1)
    ((cnt sp.1).2.2 - sp.2.count 2)).map fun t => (sp.1, 2 :: (sp.2 ++ t))

/-- The jobs of a list of blocks. -/
def chunkJobs (ps : List (ℕ × List ℕ)) : List (ℕ × List ℕ) := ps.flatMap jobsP

/-- The profile of a job: cusp `i` gets the value of its class. -/
def profJ (j : ℕ × List ℕ) : ℕ → ℕ := fun i => sval j.1 (j.2.getD i 0)

/-- The certificate check of one job: the `π`-images of the jets of order `≥ 3` are independent. -/
def jobOK (j : ℕ × List ℕ) (cert : List (ℕ × ℕ)) : Bool :=
  checkIndep ((posH (profJ j)).map uvec) cert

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

theorem indepH_of_jobOK {j : ℕ × List ℕ} {c : List (ℕ × ℕ)} (h : jobOK j c = true) :
    LinearIndepOn (ZMod 2) (fun q => bv (uvec q)) (HSet (profJ j)) := by
  have := linearIndepOn_of_check uvec (posH (profJ j)) c h
  have e : {q | q ∈ posH (profJ j)} = HSet (profJ j) := by
    ext q; simp [mem_posH]
  rw [e] at this
  exact this

/-! ### Cover and shape facts (kernel) -/

/-- **Cover check** (kernel): every partition of `22` into `30` non-decreasing parts is below a shape. -/
def coverCheck : Bool :=
  (F97.pa 22 30 0).all fun l => (List.range 13).any fun s => F97.leL l ((List.range 30).map (sasc s))

theorem coverCheck_true : coverCheck = true := by decide +kernel

/-- Facts on the shapes (kernel): the class sizes, and a top class exists. -/
def shapeCheck : Bool :=
  (List.range 13).all fun s =>
    ((List.range 30).map (scls s)).count 0 == (shp s).1 &&
      ((List.range 30).map (scls s)).count 1 == (shp s).2.1 &&
        ((List.range 30).map (scls s)).count 2 == 30 - (shp s).1 - (shp s).2.1 &&
          decide (1 ≤ 30 - (shp s).1 - (shp s).2.1)

theorem shapeCheck_true : shapeCheck = true := by decide +kernel

theorem scls_lt (s k : ℕ) : scls s k < 3 := by
  unfold scls; split_ifs <;> omega

/-! ### The cover -/

/-- **Cover**: every `m` of degree `22` on the `30` cusps is below the profile of a (not necessarily
normalised) arrangement `(s, a)` of a shape. -/
theorem cover (m : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 30, m k = 22) :
    ∃ s < 13, ∃ a : List ℕ, a.length = 30 ∧ (∀ x ∈ a, x < 3) ∧ a.count 0 = (shp s).1 ∧
      a.count 1 = (shp s).2.1 ∧ a.count 2 = 30 - (shp s).1 - (shp s).2.1 ∧
        ∀ k < 30, m k ≤ profJ (s, a) k := by
  set f : Fin 30 → ℕ := fun i => m i with hf
  set σ := Tuple.sort f with hσ
  set g : Fin 30 → ℕ := f ∘ σ with hg
  have hmono : Monotone g := Tuple.monotone_sort f
  have hsum : (List.ofFn g).sum = 22 := by
    rw [List.sum_ofFn, hg]
    show ∑ i, f (σ i) = 22
    rw [Equiv.sum_comp σ f, hf, Fin.sum_univ_eq_sum_range (fun i => m i) 30]
    exact hdeg
  have hpa : List.ofFn g ∈ F97.pa 22 30 0 := by
    refine F97.mem_pa 30 _ 22 0 (by simp) ?_ (fun _ _ => Nat.zero_le _) hsum
    rw [List.pairwise_ofFn]
    intro i j hij; exact hmono hij.le
  have hc := coverCheck_true
  simp only [coverCheck, List.all_eq_true, List.any_eq_true, List.mem_range] at hc
  obtain ⟨s, hs, hle⟩ := hc _ hpa
  have hle' : ∀ i : Fin 30, g i ≤ sasc s i := by
    intro i
    have := F97.leL_spec _ _ hle i (by simp)
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
      List.getElem_map, List.getElem_range] at this
    exact this
  set a : List ℕ := List.ofFn fun i : Fin 30 => scls s (σ.symm i) with ha
  have hsc := shapeCheck_true
  simp only [shapeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hsc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, -⟩ := hsc s hs
  have hperm : a.Perm ((List.range 30).map (scls s)) := by
    have e : (List.range 30).map (scls s) = List.ofFn fun i : Fin 30 => scls s i := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [e, ha]
    exact Equiv.Perm.ofFn_comp_perm σ.symm (fun i : Fin 30 => scls s i)
  refine ⟨s, hs, a, by simp [ha], ?_, by rw [hperm.count_eq, h0], by rw [hperm.count_eq, h1],
    by rw [hperm.count_eq, h2], ?_⟩
  · intro x hx
    rw [ha, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact scls_lt _ _
  · intro k hk
    have hk' : (⟨k, hk⟩ : Fin 30) = σ (σ.symm ⟨k, hk⟩) := by simp
    have e1 : m k = g (σ.symm ⟨k, hk⟩) := by
      simp only [hg, Function.comp, ← hk', hf]
    have e2 : profJ (s, a) k = sasc s (σ.symm ⟨k, hk⟩) := by
      show sval s (a.getD k 0) = _
      rw [ha, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
      rfl
    rw [e1, e2]
    exact hle' _

/-- Normalisation: an arrangement rotated so that a top class is at `c₀` is a job. -/
theorem normalize {s : ℕ} (hs : s < 13) {a : List ℕ} (hlen : a.length = 30) (h3 : ∀ x ∈ a, x < 3)
    (h0 : a.count 0 = (shp s).1) (h1 : a.count 1 = (shp s).2.1)
    (h2 : a.count 2 = 30 - (shp s).1 - (shp s).2.1) :
    ∃ r < 30, ∃ tl : List ℕ, a.rotate r = 2 :: tl ∧ tl.length = 29 ∧ (∀ y ∈ tl, y < 3) ∧
      tl.count 0 = (cnt s).1 ∧ tl.count 1 = (cnt s).2.1 ∧ tl.count 2 = (cnt s).2.2 := by
  have hsc := shapeCheck_true
  simp only [shapeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hsc
  have htop := (hsc s hs).2
  have hmem2 : 2 ∈ a := List.count_pos_iff.mp (by omega)
  obtain ⟨r, hr, har⟩ := List.getElem_of_mem hmem2
  refine ⟨r, by omega, ?_⟩
  have hperm := List.rotate_perm a r
  have hrl : (a.rotate r).length = 30 := by simp [hlen]
  obtain ⟨x, tl, hxt⟩ : ∃ x tl, a.rotate r = x :: tl := by
    cases h : a.rotate r with
    | nil => rw [h] at hrl; simp at hrl
    | cons x tl => exact ⟨x, tl, rfl⟩
  have hx : x = 2 := by
    have : (a.rotate r)[0]'(by omega) = a[(0 + r) % a.length]'(Nat.mod_lt _ (by omega)) :=
      List.getElem_rotate _ _ _ _
    simp only [hxt, List.getElem_cons_zero] at this
    rw [this]; simp only [Nat.zero_add, Nat.mod_eq_of_lt hr]; exact har
  subst hx
  have htl3 : ∀ y ∈ tl, y < 3 := fun y hy =>
    h3 y (hperm.subset (by rw [hxt]; exact List.mem_cons_of_mem _ hy))
  have hc : ∀ c, (2 :: tl).count c = a.count c := by
    intro c; rw [← hxt]; exact hperm.count_eq c
  have htlen : tl.length = 29 := by
    have := hrl; rw [hxt] at this; simpa using this
  have e0 : tl.count 0 = (shp s).1 := by have := hc 0; simp at this; omega
  have e1 : tl.count 1 = (shp s).2.1 := by have := hc 1; simp at this; omega
  have e2 : tl.count 2 = 30 - (shp s).1 - (shp s).2.1 - 1 := by
    have := hc 2; simp at this; omega
  exact ⟨tl, hxt, htlen, htl3, e0, e1, e2⟩

theorem profJ_rotate {s : ℕ} {a : List ℕ} (hlen : a.length = 30) (r : ℕ) (k : ℕ) (hk : k < 30) :
    profJ (s, a.rotate r) k = profJ (s, a) ((k + r) % 30) := by
  simp only [profJ]
  congr 1
  rw [List.getD_eq_getElem _ _ (by simp [hlen, hk]), List.getD_eq_getElem _ _ (by
    rw [hlen]; exact Nat.mod_lt _ (by norm_num)), List.getElem_rotate]
  simp [hlen]

/-! ### Blocks -/

theorem count_sum3 : ∀ l : List ℕ, (∀ x ∈ l, x < 3) → l.count 0 + l.count 1 + l.count 2 = l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x t ih =>
    intro h
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    interval_cases x <;> simp <;> omega

/-- Every arrangement of shape `s` with a top value at `c₀` is a job of the block of its prefix. -/
theorem mem_jobsP {s : ℕ} {tl : List ℕ} (hL : Lp s ≤ 29) (hlen : tl.length = 29) (h3 : ∀ y ∈ tl, y < 3)
    (h0 : tl.count 0 = (cnt s).1) (h1 : tl.count 1 = (cnt s).2.1) (h2 : tl.count 2 = (cnt s).2.2) :
    (s, 2 :: tl) ∈ jobsP (s, tl.take (Lp s)) := by
  set P := tl.take (Lp s) with hP
  set t := tl.drop (Lp s) with ht
  have htl : tl = P ++ t := (List.take_append_drop _ _).symm
  have ht3 : ∀ y ∈ t, y < 3 := fun y hy => h3 y (List.mem_of_mem_drop hy)
  have hmt := mem_arr t ht3
  have hPl : P.length = Lp s := by simp [hP, hlen]; omega
  have htl' : t.length = 29 - P.length := by simp [ht, hlen, hPl]
  have hc : ∀ c, t.count c = tl.count c - P.count c := by
    intro c; rw [htl, List.count_append]; omega
  simp only [jobsP, List.mem_map]
  refine ⟨t, ?_, by rw [← htl]⟩
  rw [← htl', ← h0, ← h1, ← h2, ← hc, ← hc, ← hc]
  exact hmt

/-- The prefix of an arrangement of shape `s` is a block. -/
theorem mem_genPairs {s : ℕ} (hs : s < 13) {tl : List ℕ} (hL : Lp s ≤ 29) (hlen : tl.length = 29)
    (h3 : ∀ y ∈ tl, y < 3) (h0 : tl.count 0 = (cnt s).1) (h1 : tl.count 1 = (cnt s).2.1)
    (h2 : tl.count 2 = (cnt s).2.2) : (s, tl.take (Lp s)) ∈ genPairs := by
  set P := tl.take (Lp s) with hP
  have hP3 : ∀ y ∈ P, y < 3 := fun y hy => h3 y (List.mem_of_mem_take hy)
  have hPl : P.length = Lp s := by simp [hP, hlen]; omega
  have hsum := count_sum3 P hP3
  have hle : ∀ c, P.count c ≤ tl.count c := fun c => (List.take_sublist _ _).count_le c
  have hm := mem_arr P hP3
  rw [hPl] at hm
  simp only [genPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  refine ⟨s, hs, (P.count 0, P.count 1, P.count 2), ?_, P, hm, rfl, rfl⟩
  simp only [triples, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨P.count 0, by omega, P.count 1, by omega, ?_⟩, ?_⟩
  · simp only [Prod.mk.injEq, true_and]; omega
  · have := hle 0; have := hle 1; have := hle 2
    omega

/-- The block certificates of one module give the jobs of each of its blocks. -/
theorem ok_of_check {a b : ℕ} {cs : List (List (ℕ × ℕ))}
    (h : checkJobs (chunkJobs ((genPairs.drop a).take b)) cs = true) (i : ℕ)
    (hi : i < genPairs.length) (h1 : a ≤ i) (h2 : i < a + b) :
    ∀ j ∈ jobsP (genPairs[i]'hi), ∃ c, jobOK j c = true := by
  intro j hj
  have hmem : genPairs[i]'hi ∈ (genPairs.drop a).take b := by
    have hlen : i - a < ((genPairs.drop a).take b).length := by simp; omega
    have : ((genPairs.drop a).take b)[i - a] = genPairs[i] := by
      rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [← this]; exact List.getElem_mem _
  exact checkJobs_spec _ _ h j (List.mem_flatMap.mpr ⟨_, hmem, hj⟩)

/-! ### The assembly -/

/-- A multiplicity vector of degree `22` on the `30` cusps vanishes at some cusp. -/
theorem exists_zero (m : ℕ → ℕ) (hdeg : ∑ k ∈ Finset.range 30, m k = 22) : ∃ c < 30, m c = 0 := by
  by_contra h
  push_neg at h
  have : ∑ k ∈ Finset.range 30, 1 ≤ ∑ k ∈ Finset.range 30, m k :=
    Finset.sum_le_sum fun k hk => Nat.one_le_iff_ne_zero.mpr (h k (Finset.mem_range.mp hk))
  simp at this
  omega

/-- **The formal-immersion criterion at every `∑ m_k c_k` of degree `22`**, from the job certificates
and the low certificates. -/
theorem fi61s_of_jobs (hjobs : ∀ sp ∈ genPairs, ∀ j ∈ jobsP sp, ∃ c, jobOK j c = true)
    (hlow : ∀ c < 30, LinearIndepOn (ZMod 2) v (LowSet c)) (hL : ∀ s < 13, Lp s ≤ 29) (m : ℕ → ℕ)
    (hdeg : ∑ k ∈ Finset.range 30, m k = 22) : Indep m := by
  obtain ⟨s, hs, a, hlen, h3, h0, h1, h2, hle⟩ := cover m hdeg
  obtain ⟨r, hr, tl, hrot, htl, htl3, e0, e1, e2⟩ := normalize hs hlen h3 h0 h1 h2
  obtain ⟨cert, hc⟩ := hjobs _ (mem_genPairs hs (hL s hs) htl htl3 e0 e1 e2) _
    (mem_jobsP (hL s hs) htl htl3 e0 e1 e2)
  rw [← hrot] at hc
  obtain ⟨c, hc30, hmc⟩ := exists_zero m hdeg
  apply indep_of_rot_iterate (30 - r)
  refine indep_of_parts (c := (c + 30 - r) % 30) (p := profJ (s, a.rotate r)) ?_
    (hlow _ (Nat.mod_lt _ (by norm_num))) ?_ (indepH_of_jobOK hc)
  · rw [rot_iterate _ _ _ (Nat.mod_lt _ (by norm_num))]
    have e : ((c + 30 - r) % 30 + 29 * (30 - r)) % 30 = c := by omega
    rw [e, hmc]
  · intro k hk
    rw [rot_iterate _ _ _ hk, profJ_rotate hlen r k hk]
    have e : (k + 29 * (30 - r)) % 30 = (k + r) % 30 := by omega
    rw [e]
    exact hle _ (Nat.mod_lt _ (by norm_num))

end Paper57.Stage3.Cert3.I61
