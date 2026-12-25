import Paper57.Stage4.Kato.Model

/-!
# Paper 57, Stage 4, track K: track J's `KatoInputs` from the common Kato input

Track J's `Stage3.Kato.KatoInputs FD K` (`Stage3/Kato/Hecke.lean`) has two fields on A4's `FIData`
model at the seven keys `katoKeys`:

* `finite2` ((E), the second statement of `lem:finite`): `αJ_H(ℚ)` is finite for `α` in the Hecke
  algebra killing the `A_f` with `L(f, 1) = 0`;
* `torsion_b` ((E/O), `lem:torsion` b) for `q ∈ {3, 5, 7}`), which at the four keys with `H` trivial
  repeats the core's `HeckeNewCore.torsion_b` (review J, should-fix 3).

`katoInputs_of` proves `KatoInputs FD K` (exactly its type) from the core's `KatoModel` (the one
appeal to Kato, `Model.lean`), the core's `HeckeNewCore.torsion_b`, and the per-key links
`KatoKeys4`:

* at the keys with `H` trivial, `(37, 11)`, `(43, 16)`, `(43, key43)`, `(61, key61fi)`
  (`TrivKeyLink`): (M) `Pic(X_H) = Pic(X₁(p))` is the core's `P.Pic p` (an injective map `e` sending
  `J_H(ℚ)` into `J₁(p)(ℚ)` and `A_q` to the core's `A_q`), (M) the Hecke algebra preserves `J_H(ℚ)`
  and (M, meaning of `KillsL0`) an `α` killing the `A_f` with `L(f, 1) = 0` has `proj f ∘ e ∘ α = 0`
  on `J_H(ℚ)` for those `f`. The decomposition is the core's; `torsion_b` comes from the core's
  `HeckeNewCore.torsion_b` (no new torsion input at these keys);
* at the keys with `H` non-trivial, `(61, 21)` (`#H = 2`, index `15`), `(67, 21)` (`#H = 3`, index
  `11`), `(97, 20)` (`#H = 6`, index `8`) (`HKeyLink`): (M) the pull-back `π^* : Pic(X_H) → Pic(X₁(p))`
  composed with the core's projections `proj f`, `f` with character trivial on `H`, has finite kernel
  on `J_H(ℚ)` (the isogeny decomposition of `J_H`), (M) the Hecke algebra preserves `J_H(ℚ)`, (M,
  meaning of `KillsL0`) as above with `proj f ∘ π^*`, and (E/O) `lem:torsion` b) for `J_H` (the
  paper's Eichler–Shimura argument on `X_H` itself; the route through the core's statement for `J₁(p)`
  with `π^*`, `π_*` only shows that `#H · A_q` kills `J_H(ℚ)_tors`, as `π_* A_q π^* = #H · A_q`).

A character `χ` modulo `p` is trivial on `H ⊆ Δ(p)` of index `i` iff `orderOf χ ∣ i`: the preimage of
`H` in the cyclic group `(ℤ/pℤ)^×` is its subgroup of index `i`, i.e. of the `i`-th powers.
The indices are those of `Unify/FIParams.lean` (`index 15 in Delta(61)`, `index 11 in Delta(67)`,
`index 8 in Delta(97)`, from `audit11/FI/FI61_export.log` line 10, `FI67_export.log` line 7,
`degree20/run_fi.py` line 4).

`KatoBundle4` is track J's `KatoBundle` with `kato` replaced by `KatoKeys4`; `toKatoBundle` gives
`KatoBundle FD`, hence `premise_cusps`, `premise43`, `premise61`.
-/

namespace Paper57.Stage4.Kato

set_option autoImplicit false

open Paper57 Paper57.Stage2 Paper57.Stage2.Sieve Paper57.Stage2.Global Paper57.Stage2.FI Paper57.Stage2.Hecke
  Paper57.Stage3.Unify Paper57.Stage3.Kato

variable {X : X1Model} {F : F2Model}

/-- The keys of `katoKeys` at which `H` is trivial (`Unify/FIParams.lean`: `(37, 11)` index `18`,
`(43, 16)` index `21`, `key43` and `key61fi` "H trivial"). -/
def trivKeys : List (ℕ × ℕ) := [(37, 11), (43, 16), (43, key43), (61, key61fi)]

/-- `katoKeys` consists of `trivKeys` and the three keys with `H` non-trivial. -/
theorem katoKeys_cases {pk : ℕ × ℕ} (h : pk ∈ katoKeys) :
    pk ∈ trivKeys ∨ pk = (61, 21) ∨ pk = (67, 21) ∨ pk = (97, 20) := by
  have : pk = (37, 11) ∨ pk = (43, 16) ∨ pk = (61, 21) ∨ pk = (67, 21) ∨ pk = (97, 20) ∨
      pk = (43, key43) ∨ pk = (61, key61fi) := by
    simpa [katoKeys, cuspTable] using h
  rcases this with h | h | h | h | h | h | h <;> subst h <;> simp [trivKeys]

/-- `J_H(ℚ)` (A4's `FIData`) is closed under subtraction. -/
theorem fdJ_sub_mem (FD : FIData X F) (p k : ℕ) :
    ∀ a ∈ FD.J p k, ∀ b ∈ FD.J p k, a - b ∈ FD.J p k := fun a ha b hb => by
  change FD.pdeg p k (a - b) = 0
  rw [map_sub, show FD.pdeg p k a = 0 from ha, show FD.pdeg p k b = 0 from hb, sub_self]

/-- The link at a key `(p, k)` with `H` trivial (`X_H = X₁(p)`). Categories: (M) model comparison. -/
structure TrivKeyLink (FD : FIData X F) (K : KatoData FD) {P : X1Pic X} (T : HeckeOps P F)
    (N : NewformData P) (p k : ℕ) : Type where
  /-- the identification of `Pic(X_H)` (A4's `FD.Pic p k`) with the core's `Pic(X₁(p))` -/
  e : FD.Pic p k →+ P.Pic p
  /-- (M) the identification is injective (`X_H = X₁(p)` as `H` is trivial) -/
  e_inj : Function.Injective e
  /-- (M) it maps `J_H(ℚ)` into `J₁(p)(ℚ)` (degree `0` to degree `0`) -/
  e_J : ∀ c ∈ FD.J p k, e c ∈ P.J p
  /-- (M) `A_q = T_q - 1 - q⟨q⟩` of track J's data is the core's `A_q` (`HeckeOps.AqP`), on
  `J_H(ℚ)`, for `q ∈ {3, 5, 7}` -/
  e_Aq : ∀ q ∈ ({3, 5, 7} : Finset ℕ), ∀ c ∈ FD.J p k, e (K.Aq p k q c) = T.AqP p q (e c)
  /-- (M) the elements of track J's Hecke algebra (`KatoData.Hecke`, endomorphisms of `J_H`) preserve
  `J_H(ℚ)` -/
  hecke_J : ∀ α ∈ K.Hecke p k, ∀ c ∈ FD.J p k, α c ∈ FD.J p k
  /-- (E)/(M, the meaning of `KatoData.KillsL0`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) an `α` in the Hecke algebra which kills the abelian
  subvarieties `A_f ⊆ J_H` with `L(f, 1) = 0` satisfies `proj f ∘ α = 0` on `J_H(ℚ)` for these `f`
  (`α` commutes with the projections and acts on `A_f` by `0`) -/
  kill : ∀ α ∈ K.Hecke p k, K.KillsL0 p k α → ∀ f : N.Orb p, N.Lzero f →
    ∀ c ∈ FD.J p k, N.proj f (e (α c)) = 0

/-- The link at a key `(p, k)` with `H ⊆ Δ(p)` non-trivial of index `idx`. Categories: (M) model
comparison, (E/O) `lem:torsion` b). -/
structure HKeyLink (FD : FIData X F) (K : KatoData FD) {P : X1Pic X} (N : NewformData P)
    (p k idx : ℕ) : Type where
  /-- the pull-back `π^* : Pic(X_H) → Pic(X₁(p))` along `π : X₁(p) → X_H` -/
  pb : FD.Pic p k →+ P.Pic p
  /-- (E)/(M) (classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) the isogeny decomposition of `J_H` (proof of `lem:finite`): `J_H ∼ ∏ A_f` over the orbits
  whose character is trivial on `H` (`orderOf χ ∣ idx`), the map being `proj f ∘ π^*` (`π^*` has finite
  kernel, `π_*π^* = #H`, its image is isogenous to the product of the `A_f` with character trivial on
  `H`, and `proj f ∘ π^* = 0` for the other `f`); so its kernel on `J_H(ℚ)` is finite -/
  decomp : {c | c ∈ FD.J p k ∧ ∀ f : N.Orb p, orderOf (N.chi f) ∣ idx → N.proj f (pb c) = 0}.Finite
  /-- (M) the elements of track J's Hecke algebra (`KatoData.Hecke`, endomorphisms of `J_H`) preserve
  `J_H(ℚ)` -/
  hecke_J : ∀ α ∈ K.Hecke p k, ∀ c ∈ FD.J p k, α c ∈ FD.J p k
  /-- (E)/(M, the meaning of `KatoData.KillsL0`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) an `α` in the Hecke algebra of `J_H` which kills the
  abelian subvarieties `A_f ⊆ J_H` (character trivial on `H`) with `L(f, 1) = 0` satisfies
  `proj f ∘ π^* ∘ α = 0` on `J_H(ℚ)` for these `f` (`π^*` and `proj f` are Hecke-equivariant and `α`
  acts on `A_f` by `0`) -/
  kill : ∀ α ∈ K.Hecke p k, K.KillsL0 p k α → ∀ f : N.Orb p, orderOf (N.chi f) ∣ idx → N.Lzero f →
    ∀ c ∈ FD.J p k, N.proj f (pb (α c)) = 0
  /-- (E/O) `lem:torsion` b), first sentence, for `J_H` and `q ∈ {3, 5, 7}` (odd primes `≠ p`):
  `A_q` kills `J_H(ℚ)_tors` (the paper's proof: Eichler–Shimura `T_q = Frob_q + q⟨q⟩Frob_q^{-1}` on
  `X_H` modulo `q`, and `[katz, Appendix, Lemma]`, Invent. Math. 62 (1981), p. 502, checked by track J
  in `Katz1980_IM62_LOG_0030.pdf`, pp. 501–502). Track J's
  `KatoInputs.torsion_b` restricted to this key. -/
  torsion_b : ∀ q ∈ ({3, 5, 7} : Finset ℕ), ∀ c ∈ FD.J p k, IsOfFinAddOrder c → K.Aq p k q c = 0

/-- The per-key links replacing track J's `KatoInputs` (with the core's `KatoModel` and
`HeckeNewCore`). -/
structure KatoKeys4 (FD : FIData X F) (K : KatoData FD) {P : X1Pic X} (T : HeckeOps P F)
    (N : NewformData P) : Type where
  /-- (M) the links at the four keys with `H` trivial -/
  triv : ∀ pk ∈ trivKeys, TrivKeyLink FD K T N pk.1 pk.2
  /-- (M), (E/O) the link at `(61, 21)`, `#H = 2`, index `15` -/
  h61 : HKeyLink FD K N 61 21 15
  /-- (M), (E/O) the link at `(67, 21)`, `#H = 3`, index `11` -/
  h67 : HKeyLink FD K N 67 21 11
  /-- (M), (E/O) the link at `(97, 20)`, `#H = 6`, index `8` -/
  h97 : HKeyLink FD K N 97 20 8

/-! ## The second statement of `lem:finite` at the keys -/

/-- `finite2` at a key with `H` trivial: the core's decomposition through the identification `e`. -/
theorem finite2_triv {FD : FIData X F} {K : KatoData FD} {P : X1Pic X} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (M : KatoModel P IsStrange N) {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (L : TrivKeyLink FD K T N p k) {α : FD.Pic p k →+ FD.Pic p k} (hα : α ∈ K.Hecke p k)
    (hk : K.KillsL0 p k α) : (α '' FD.J p k).Finite := by
  have := M.orb_finite p hp h5
  have hK : {c | c ∈ FD.J p k ∧ ∀ f : N.Orb p, ((N.proj f).comp L.e) c = 0}.Finite :=
    ((M.decomp p hp h5).preimage L.e_inj.injOn).subset fun c hc => ⟨L.e_J c hc.1, hc.2⟩
  refine finite_of_proj (fun f : N.Orb p => (N.proj f).comp L.e) (fdJ_sub_mem FD p k) hK ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact L.hecke_J α hα c hc
  · intro f
    by_cases hf : N.Lzero f
    · refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact L.kill α hα hk f hf c hc
    · have := M.kato p hp h5 f hf
      exact Set.toFinite _

/-- `finite2` at a key with `H` non-trivial: the decomposition of `J_H` through `π^*`. -/
theorem finite2_H {FD : FIData X F} {K : KatoData FD} {P : X1Pic X}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (M : KatoModel P IsStrange N) {p k idx : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (L : HKeyLink FD K N p k idx) {α : FD.Pic p k →+ FD.Pic p k} (hα : α ∈ K.Hecke p k)
    (hk : K.KillsL0 p k α) : (α '' FD.J p k).Finite := by
  have := M.orb_finite p hp h5
  have hK : {c | c ∈ FD.J p k ∧
      ∀ f : {f : N.Orb p // orderOf (N.chi f) ∣ idx}, ((N.proj f.1).comp L.pb) c = 0}.Finite :=
    L.decomp.subset fun c hc => ⟨hc.1, fun f hf => hc.2 ⟨f, hf⟩⟩
  refine finite_of_proj (fun f : {f : N.Orb p // orderOf (N.chi f) ∣ idx} => (N.proj f.1).comp L.pb)
    (fdJ_sub_mem FD p k) hK ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact L.hecke_J α hα c hc
  · intro f
    by_cases hf : N.Lzero f.1
    · refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact L.kill α hα hk f.1 f.2 hf c hc
    · have := M.kato p hp h5 f.1 hf
      exact Set.toFinite _

/-- `torsion_b` at a key with `H` trivial, from the core's `HeckeNewCore.torsion_b`. -/
theorem torsion_b_triv {FD : FIData X F} {K : KatoData FD} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F} {N : NewformData P}
    (hN : HeckeNewCore R H P RC RP T) {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq7 : 7 < p) (L : TrivKeyLink FD K T N p k) :
    ∀ q ∈ ({3, 5, 7} : Finset ℕ), ∀ c ∈ FD.J p k, IsOfFinAddOrder c → K.Aq p k q c = 0 := by
  intro q hq c hc ht
  have hq' : q.Prime ∧ q ≠ 2 ∧ q ≠ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by omega⟩
  have h0 : L.e (K.Aq p k q c) = L.e 0 := by
    rw [L.e_Aq q hq c hc, map_zero]
    exact hN.torsion_b p hp h5 q hq'.1 hq'.2.1 hq'.2.2 (L.e c) (L.e_J c hc)
      (L.e.isOfFinAddOrder ht)
  exact L.e_inj h0

/-- **Track J's `KatoInputs FD K`** (exactly its type) from the core's `KatoModel` and
`HeckeNewCore`, and the per-key links: `finite2` at all seven keys (including the three with `H`
non-trivial) from the one Kato input; `torsion_b` at the four keys with `H` trivial from the core's
`HeckeNewCore.torsion_b`, at the other three from `HKeyLink.torsion_b`. -/
theorem katoInputs_of {FD : FIData X F} {K : KatoData FD} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (M : KatoModel P IsStrange N) (hN : HeckeNewCore R H P RC RP T) (L : KatoKeys4 FD K T N) :
    KatoInputs FD K where
  finite2 := by
    intro pk hpk α hα hk
    rcases katoKeys_cases hpk with ht | rfl | rfl | rfl
    · have hfacts : pk.1.Prime ∧ 5 ≤ pk.1 := by
        simp only [trivKeys, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      exact finite2_triv M hfacts.1 hfacts.2 (L.triv pk ht) hα hk
    · exact finite2_H M (by norm_num) (by norm_num) L.h61 hα hk
    · exact finite2_H M (by norm_num) (by norm_num) L.h67 hα hk
    · exact finite2_H M (by norm_num) (by norm_num) L.h97 hα hk
  torsion_b := by
    intro pk hpk
    rcases katoKeys_cases hpk with ht | rfl | rfl | rfl
    · have hfacts : pk.1.Prime ∧ 5 ≤ pk.1 ∧ 7 < pk.1 := by
        simp only [trivKeys, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num⟩
      exact torsion_b_triv hN hfacts.1 hfacts.2.1 hfacts.2.2 (L.triv pk ht)
    · exact L.h61.torsion_b
    · exact L.h67.torsion_b
    · exact L.h97.torsion_b

/-! ## Track J's bundle with the common input -/

/-- Track J's `KatoBundle FD` with the field `kato : KatoInputs FD K` replaced by the per-key links
`keys : KatoKeys4` (over the core's `P`, `T` and newform data `N`); the records `cusps`, `k43`, `k61`
are unchanged. -/
structure KatoBundle4 (FD : FIData X F) {P : X1Pic X} (T : HeckeOps P F) (N : NewformData P) :
    Type 1 where
  /-- Abstract data: `A_q`, the Hecke algebra and the predicate "kills the `A_f` with
  `L(f, 1) = 0`" on `Pic(X_H)` at the keys (track J's `KatoData`) -/
  K : KatoData FD
  /-- (M), and (E/O) at the three keys with `H` non-trivial: the per-key links (`KatoKeys4`) -/
  keys : KatoKeys4 FD K T N
  /-- (M)+(F) the records at the entries of `cuspTable` (as `Stage3.Kato.KatoBundle.cusps`, whose
  docstring lists the archive computations) -/
  cusps : ∀ r ∈ cuspTable, KatoKey FD K r.p r.key
  /-- (M)+(F) the record at `key43` (as `Stage3.Kato.KatoBundle.k43`) -/
  k43 : KatoKey FD K 43 key43
  /-- (M)+(F) the record at `key61fi` (as `Stage3.Kato.KatoBundle.k61`) -/
  k61 : KatoKey FD K 61 key61fi

/-- Track J's `KatoBundle FD` from `KatoBundle4`, the core's `KatoModel` and `HeckeNewCore`. -/
def KatoBundle4.toKatoBundle {FD : FIData X F} {R : RedModel X F} {H : HeckeF2 F} {P : X1Pic X}
    {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (B : KatoBundle4 FD T N) (M : KatoModel P IsStrange N) (hN : HeckeNewCore R H P RC RP T) :
    KatoBundle FD where
  K := B.K
  kato := katoInputs_of M hN B.keys
  cusps := B.cusps
  k43 := B.k43
  k61 := B.k61

/-- `FIInputs10.premise_cusps` from the Stage 4 inputs. -/
theorem KatoBundle4.premise_cusps {FD : FIData X F} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (B : KatoBundle4 FD T N) (M : KatoModel P IsStrange N) (hN : HeckeNewCore R H P RC RP T) :
    ∀ r ∈ cuspTable, FD.Premise r.p r.key :=
  (B.toKatoBundle M hN).premise_cusps

/-- `FIInputs10.premise43` from the Stage 4 inputs. -/
theorem KatoBundle4.premise43 {FD : FIData X F} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (B : KatoBundle4 FD T N) (M : KatoModel P IsStrange N) (hN : HeckeNewCore R H P RC RP T) :
    FD.Premise 43 key43 :=
  (B.toKatoBundle M hN).premise43

/-- `FIInputs10.premise61` from the Stage 4 inputs. -/
theorem KatoBundle4.premise61 {FD : FIData X F} {R : RedModel X F} {H : HeckeF2 F}
    {P : X1Pic X} {RC : RatCusps X} {RP : X1RedPic P R} {T : HeckeOps P F}
    {IsStrange : (p : ℕ) → DirichletCharacter ℂ p → Prop} {N : NewformData P}
    (B : KatoBundle4 FD T N) (M : KatoModel P IsStrange N) (hN : HeckeNewCore R H P RC RP T) :
    FD.Premise 61 key61fi :=
  (B.toKatoBundle M hN).premise61

end Paper57.Stage4.Kato
