# Inputs to `Paper57.Stage4.main`

Start with [`Stage4.Inputs`](Paper57/Stage4/Main.lean). Each heading links to the Lean
declaration. The labels in the third column link to the [manuscript](../paper/sections/).

## How to read the index

| Tag | Meaning |
|---|---|
| E | Result from the literature |
| O | Mathematical argument in the paper |
| M | Identification of a model or of the objects used in a calculation |
| F | Finite computational evidence |
| data | An object or function supplied as input |
| untagged | See the field type in the linked Lean declaration |

[`inventory.py`](scripts/inventory.py) finds 137 structures by following field types and
`extends` clauses. It extracts tags from documentation comments. This is a heuristic index.
It skips structure parameters and can include extra structures when several share a name.
For example, the index includes `DivCurve.Link`, `DivRed.Link` and `DivAction.Link` even
though their instances are constructed from other inputs. Consult the Lean types for the
exact hypotheses.

## [`Inputs`](Paper57/Stage4/Main.lean#L18)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `core` | structure |  | Section 4 apart from Proposition 4.11, with the models shared by Sections 4–6 |
| `large` | structure |  | the remaining inputs of Proposition 4.11 |
| `loc` | structure |  | Sections 5 and 6, over the models of `core` |

## [`Core5`](Paper57/Stage4/Final4.lean#L66)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `cusps` | structure |  | Abstract data: the cusps of `X₁(p)` over `ℚ` with their degrees and the diamond operators on them. The closed points of `X₁(p)` over `ℚ` are those of the concrete model `Geom.tcModel cusps.toCuspData`: the non-cuspidal ones are the closed points of Tau Ceti's `Y₁(p)_ℚ` (`TauCeti.AlgebraicGeometry.UniversalTate.yOne`) with their residue degrees and the concrete diamond operators (`Geom.diaYc`), and the point of a witness is its moduli point (`Geom.witnessCl`). Replaces Stage 2's abstract `X : X1Model`. Outside the paper's range (review Geom, should-fix 2): for `p = 4` and composite `p` the non-cuspidal points are the genuine closed points of `Y₁(p)_ℚ`, with `⟨a⟩ = id`; for `p < 4` there is one placeholder point `small` of degree `1`. The fields that mention `X` or `G` without a guard `p` prime `≥ 5`: `hR` (`RedLink.red_deg`, `red_dia`; conventions in the docstring of `hR`), `geomB.cmF` (`CMInputsF`) and the CM-field inputs (true for `p ≥ 4`; at `small` they need placeholder CM data), `gcusps` (`GeomCuspData`) and `cusp_pos` (true if `Cusp p` at the other levels is the actual cusps or empty), `P.c0` (needs `X.Cl p` inhabited). Every other field is guarded or at a fixed prime level. |
| `cusp_pos` | M |  | (M) the cusps have positive degree |
| `gcusps` | M |  | Abstract data: the geometric cusps of `X₁(p)` with the Galois action and the (M) facts that the closed cusps are their Galois orbits (`Geom.GeomCuspData`). The geometric points of `X₁(p)` are those of the concrete model `Geom.tcGeom gcusps gextra`: the non-cuspidal ones are the `ℚ̄`-points of Tau Ceti's `Y₁(p)` (embeddings of residue fields into `ℚ̄`), with `Gal(ℚ̄/ℚ)` acting by composition. Replaces Stage 2's abstract `G : X1Geom X`. |
| `gextra` | structure |  | Abstract data: the diamond operators on the geometric cusps, the orders of the automorphism groups of CM curves and the CM predicate (`Geom.GeomExtra2`); the diamond operators on the `ℚ̄`-points of `Y₁(p)` are concrete (`Geom.gdiaT`) |
| `geomB` | M, E |  | (M, E, E/O) as `geomB` of Stage 3 (`X1GeomLinkBF`), without the fields `curve_valid` (closed points are the Galois orbits of geometric points) and `cl_gdia`, `gdia_mul`, `gdia_pm1` (the diamond operators), which hold for the concrete model (`Geom.tcGeom_valid`, `Geom.tcGeom_cl_gdia`, `Geom.tcGeom_gdia_mul`, `Geom.tcGeom_gdia_pm1`) given the same facts on the cusps (`cuspDia`). |
| `cuspDia` | M |  | (M) the diamond facts of `X1GeomLinkBF` restricted to the (abstract) cusps |
| `Q` | structure |  | Abstract data: `X₀(p)`, `X_H` (`#H = (p-1)/(2 str(p))`) and the quotient maps. |
| `quot` | M |  | (M) The quotient maps are morphisms over `ℚ`, `X₁(p) → X₀(p)` is `Δ(p)`-invariant. |
| `P` | structure |  | Abstract data: divisor classes over `ℚ`, `T₂`, `⟨a⟩`, a rational cusp. |
| `pic` | M |  | (M, and (E) for `T₂ c₀`) See `X1PicLink`. |
| `IsStrange` | data | [DSt, Definition 5.1] | Abstract data: `IsStrange p χ` means that the Dirichlet character `χ` modulo `p` (mathlib's `DirichletCharacter ℂ p`) is strange (`[DSt, Definition 5.1]`: `χ` is non-trivial and even, and some newform of weight `2`, level `p` and character `χ` has `L(f, 1) = 0`). Then `str(p) = strOf p (IsStrange p)` is the order of the group they generate. Only evenness is imposed (`strange_even`); non-triviality is not needed. It stands for the actual predicate of `[DSt, Definition 5.1]` at every prime; `strange_orders` pins it down only for `p < 10^5` (review 2026-12-23, S4). |
| `strange_even` | M |  | (M, definition) strange characters are even. |
| `strange_orders` | E/F | [DSt, Proposition 5.2 and Table 2] | (E/F) `[DSt, Proposition 5.2 and Table 2]` (transcribed in `strangeRaw`): for `p < 10^5`, the orders of the strange characters modulo `p` are exactly the orders listed for `p` in Table 2 (none if `p` is not listed). (Stage 1 assumed the consequence `str(p) = strTable p`, now `GlobalCoreBase.str_eq`.) |
| `gH_eq` | M |  | (M, definition of `X_H`) `X_H = X₁(p)/H` for the subgroup `H = ⟨r^{str(p)}⟩` of `Δ(p)`, `r` a primitive root (`gHdef`): the unique subgroup of order `(p-1)/(2 str(p))`, on which all the strange characters are trivial (`gH_ord`, `gH_ker` are proved). |
| `DS75_large` | E/O | [`lem:orbits`](../paper/sections/02_notation.tex#L39), [`prop:DS41`](../paper/sections/04_global.tex#L132), [`prop:DS75`](../paper/sections/04_global.tex#L123), [DSt, Corollary 7.5 and its proof] | (E/O) `prop:DS75` (`[DSt, Corollary 7.5 and its proof]` with `κ = 720`) for `d ≥ 80` only, stated for every non-cuspidal closed point `x` of degree `d` (c) is about the image of `x` on `X_H`). For `d ≤ 79` it is *proved* (`GlobalCoreBase.DS75`) from `prop:DS41` (proved), `lem_finite_gen`, `gon_bound` and `lem:orbits` b) (proved); the main theorem only uses `d ≤ 22`. |
| `mazur` | E | [mazur78, Theorem 1] | (E) Mazur `[mazur78, Theorem 1]` on the model's `X₀(p)`. |
| `gon` | data |  | Abstract data: `gon p = gon_ℚ X₁(p)`. |
| `gon_bound` | E |  | (E) as `GlobalCore.gon_bound`. |
| `gon_47` | E |  | (E) as `GlobalCore.gon_47`. |
| `picDia` | M |  | (M) `⟨1⟩ = 1` and `⟨ab⟩ = ⟨a⟩⟨b⟩` on `Pic p`. |
| `kato4` | E, M, F | [kato, Cor. 14.3 (2)] | (E)+(M)+(F) track K's single Kato input on the core's data (`Kato.KatoCore4`): the newform decomposition of `J₁(p)` as data (`NewformData`: orbits, characters, `L(f,1) = 0`, `A_f(ℚ)`, the projections), (E) Kato's theorem `[kato, Cor. 14.3 (2)]` (field `model.kato`, the only appeal to Kato), (E)/(M) the classical decomposition and diamond facts (Shimura's isogeny decomposition, multiplicity one; relabelled after review K), and the (F) winding record `J1_rec` at `41, 47, 59, 71`. Gives `lem_finite_gen` (`KatoCore4.lem_finite_gen`) and `J1_finite` (`KatoCore4.J1_finite`), and track J's Kato premises at the seven keys (`LocalInputs11.katoB`). |
| `lem_torsion_b` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64) | (E) `lem:torsion` b) for `H` trivial on the model: `A₂` kills `J₁(p)(ℚ)_tors`. |
| `picComm` | M | [`prop:DS41`](../paper/sections/04_global.tex#L132) | (M) `T₂` commutes with the diamond operators on `Pic p` (used to prove `prop:DS41`). |
| `closedIn` | E, M | [`lem:closed`](../paper/sections/02_notation.tex#L96), [Hartshorne, II.6.9] | (E), (M) the narrower inputs of `lem:closed` (track B, `Closed.ClosedInputs`: (E) `deg f` is the degree of the polar divisor [Hartshorne, II.6.9]; (M) the definitions of gonality and polar divisor and linear equivalence over `ℚ`). Replaces Stage 2's field `closed`, category O (`Closed.closed_of`). |
| `dst22` | E | [DSt, Proposition 2.2] | (E) `[DSt, Proposition 2.2]` for `A₂`, see `DSt22`. |
| `F` | structure |  | Abstract data: the closed points of `X₁(p)_{𝔽₂}` (track A's model, shared). |
| `R` | structure |  | Abstract data: the specialisation of closed points of `X₁(p)` modulo `2` (shared). |
| `hR` | M |  | (M) specialisation preserves degree and commutes with the diamond operators, at every prime (track A's `RedLink`; Stage 2's `SubcoverInputs.red` at `97, 101, 193` is derived from it). `Sieve.RedLink.red_dia` and `red_deg` are unguarded (all `p`, all `a`, no `p ∤ a`; review A, should-fix 3). For the concrete `X` they force conventions at the levels outside the paper's range (review Geom, should-fix 1): (1) for `p` prime `≥ 5` and `p ∣ a`, `F.dia a = id` on the image of the reduction and `cusps.diaC a = id`; (2) for `p < 4`, a divisor of degree `1` on `F.Pt p` for the placeholder point `small`; (3) for composite `p ≥ 4`, points of `F.Pt p` matching the closed points of `Y₁(p)_ℚ`, on which `X.dia = id`. The field alone is satisfiable over the concrete `X` (`Geom.redLink_tcModel_of`: the guarded `Comp.RedLinkG` of a reduction map gives a model with track M's junk `F`, `R`); its joint satisfiability with the other fields over `F` is not proved (review M, should-fix 2). `Global.RedLinkAt.red_dia` is guarded; guarding the Stage 2 structure would remove the conventions (a Stage 2 edit). |
| `RC` | structure |  | Abstract data: the rational cusps (shared). |
| `ratCusp` | M |  | (M) `RatCuspLink` at every prime `p ≥ 5` (rational cusps are cusps of degree `1`, permuted freely by `Δ(p)`, `Δ(p)` preserves the non-cuspidal points, every `𝔽₂`-rational cusp is the reduction of a rational cusp). Stage 2's `SubcoverInputs.ratCusp` is an instance. |
| `RP` | structure |  | Abstract data: divisor classes on `X₁(p)_{𝔽₂}` and the reduction of classes (shared). |
| `redPic` | M, E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [NNWZZ, Theorem 1.6] | (M) `redP_cls` and (E) `red_inj` (`lem:torsion` d), `[NNWZZ, Theorem 1.6]`), at every prime `p ≥ 5`. Stage 2's `SubcoverInputs.redPic` is an instance. |
| `M` | structure |  | Abstract data: `X_H` modulo `2`, for the `H` of `Q` (of order `(p-1)/(2 str(p))`). |
| `xh2B` | M, E, M, E | [`lem:subcover`](../paper/sections/04_global.tex#L202) | (M, E) the inputs of `lem:subcover` at `p = 97, 101, 193`, with `h = (p-1)/(2 str(p)) = #H`, with the moduli step proved (track B, `SubcoverMod.XH2LinkB`: (M) the moduli data `FrobPt.Valid`, (E) the characteristic polynomial and degree form of the Frobenius composed with an automorphism; `toLink` gives Stage 2's `XH2Link`). |

## [`LargeInputs5`](Paper57/Stage4/Final4.lean#L522)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `oesterle` | E | [DKSS, Theorem 6.1] | (E) as `LargeInputs.oesterle` (`[DKSS, Theorem 6.1]`). |
| `C` | E | [`cor:bound`](../paper/sections/04_global.tex#L87), [`lem:intersection`](../paper/sections/04_global.tex#L12), [`prop:dyadic`](../paper/sections/04_global.tex#L53) | The inputs of `cor:bound`: the narrower inputs of `lem:intersection` and of `prop:dyadic` (tracks B and D), (E) Hasse and Waterhouse, and the datum `WindIndep`. |
| `nonstrangeH` | F, M, E | [`lem:nonstrange`](../paper/sections/04_global.tex#L142), [DSt, Def. 5.1] | (F), (M), (E) the narrower inputs of the `nonstrange` records (track E, `Nonstrange.NonstrangeInputs`, for the rows of `largeRows`): (F) per pair `(p, n)` what the computation certifies (an auxiliary prime `q` with `q ∤ 6p(p-1)`, `n ∣ q - 1`, and a Padé certificate of linear complexity `k = dim V₀` for `d = 19, …, 22`, resp. Magma's `BerlekampMassey` linear complexity for the `615` pairs of `d = 18`); (M), (E) an integral model (track H, `Final2.NonstrangeH`: the cuspidal lattice step proved) reducing to the `𝔽_q` run and base-changing to `ℂ` for every even character of order `n`; (E) the projection of `{0,∞}` to an eigenspace is a non-zero multiple of `L(f,1)` [Merel 1994, Prop. 14], [Diamond–Shurman, Prop. 5.10.1, Thm 5.10.2]; (M, definition) [DSt, Def. 5.1]. `lem:nonstrange` itself and the certificate step are proved (`Nonstrange.nonstrange_strangeOrd`). Replaces Stage 1's field `nonstrange` (finite evidence resting on `lem:nonstrange`, category O). The narrowing is semantic, not formal: the modular-symbol spaces are abstract data, so these inputs are formally equivalent to the old field (review E). |

## [`LocalInputs11`](Paper57/Stage4/Final4.lean#L325)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `H` | structure |  | Hecke operators and principal divisors on `X₁(p)_{𝔽₂}` |
| `gon_37` | E, F | [`prop:gonality`](../paper/sections/02_notation.tex#L80), [DvH, Table 1] | (E) `prop:gonality` b) (`[DvH, Table 1]`): `gon_ℚ X₁(37) = 18`. (These three (E) statements about `X₁(p)` in characteristic `0` would belong with the core's `gon` facts rather than with the (F) records of `LocalInputs9`; review A, should-fix 4, cosmetic, not moved.) |
| `gon_41` | E | [`prop:gonality`](../paper/sections/02_notation.tex#L80), [varivoda, Theorem D] | (E) `prop:gonality` b) (`[varivoda, Theorem D]`): `gon_ℚ X₁(41) = 22`. |
| `gon_43` | E | [`prop:gonality`](../paper/sections/02_notation.tex#L80), [varivoda, Theorem D] | (E) `prop:gonality` b) (`[varivoda, Theorem D]`): `gon_ℚ X₁(43) = 24`. |
| `fdia` | M |  | (M) the diamond operators on `X₁(p)_{𝔽₂}` form an action of `(ℤ/pℤ)^×` and depend only on `a mod p` (`F2DiaLink`; for `p ∣ a` the convention `⟨a⟩ := ⟨a mod p⟩ = ⟨0⟩`, with `⟨0⟩` any map, makes `dia_mod` true; review A2, W1). OPEN (review A, should-fix 3): `Stab.F2DiaLink.dia_mod` is unguarded (all `a`, `b`, no `p ∤ a`) and holds only under that convention. |
| `frob2In` | E, M | [`lem:frob2`](../paper/sections/05_local.tex#L33), [NajmanBounds, Lemma 3.2], [Stevens, TAMS 291 (1985), (4.4)–(4.10)] | (E), (M) the narrower inputs of `lem:frob2` (track B, `Frob2.Frob2Inputs`, with the Frobenius action on the cusps narrowed by track F, `Leaves.CuspFrob.Frob2InputsC`: (E) `Φ² = ⟨2⟩` on the supersingular points [NajmanBounds, Lemma 3.2]; (E)+(M) the Galois action on the cusps [Stevens, TAMS 291 (1985), (4.4)–(4.10)] with the comparison of moduli interpretations; (M) reduction and geometric points over `𝔽̄₂`). Replaces A's field `frob2`, category O (`Frob2.frob2_of`, `Frob2InputsC.toFrob2Inputs`). |
| `equiv` | M |  | (M) the diamond operators on `X₁(p)_{𝔽₂}` preserve degree and kind, `⟨-1⟩ = 1`, `A_q` commutes with them and they preserve principal divisors, for every prime `p ≥ 5` (`F2Equiv`; replaces Stage 2's `equiv53` and the per-level `deg_dia`, `A_dia`, `A_dia2`, `HeckeNew.A_dia`) |
| `rep53` | data |  | the closed point of `X₁(53)_{𝔽₂}` of each census source |
| `census53` | M/F |  | (M/F) the census of `X₁(53)_{𝔽₂}` in degree `≤ 21` |
| `records53` | F |  | (F) the non-principality records of the sieve at `53` |
| `repOrd` | data |  | the closed point of each census source at the ordinary-only levels |
| `censusOrd` | M/F |  | (M/F) the censuses at the ordinary-only levels |
| `recordsOrd` | F |  | (F) the type records of the sieve at the ordinary-only levels |
| `repMix` | data |  | the closed point of each census source at `73, 89, 109` |
| `censusMix` | M/F | [`lem:frob2`](../paper/sections/05_local.tex#L33) | (M/F) the censuses at `73, 89, 109` (without `lem:frob2`, which is `frob2`) |
| `recordsMix` | F |  | (F) the records of the sieve at `73, 89, 109` |
| `rep61` | data |  | the closed point of each census source at `61` |
| `census61` | M/F |  | (M/F) the census at `61` (`ss15_fixed` is derived from `frob2`, `A_dia` from `equiv`, `o20_orbit` holds by definition of `excOf`) |
| `records61` | F |  | (F) the records of the sieve at `61` |
| `rep97` | data |  | the closed point of each census source at `97` |
| `census97` | M/F |  | (M/F) the census at `97` |
| `records97` | F |  | (F) the type records of the sieve at `97` |
| `rep41` | data |  | the closed point of each census source at `41` |
| `census41` | M/F |  | (M/F) the census at `41` (`ss5_sq` from `frob2`, `deg_dia`/`A_dia` from `equiv`, `o14_orbit` by definition of `excOf`) |
| `rest41` | F |  | (F) the native-Magma fields `ss`, `nc` of `Records41`, verbatim (`Sieve.Records41Rest`) |
| `sieve41` | M, E, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), (E)+(M) and (M) with (F) data, (F): the inputs of track S's `lem:mult` certificates for the fields `single`, `pair8`, `mixed` of `records41`: (M) `PrincipalLink` (the abstract `HeckeF2.Principal` is principality in the function field `K` of `X₁(41)_{𝔽₂}`, `TauCeti.IsFunctionField (ZMod 2) K`, closed points = places), (E)+(M) with (F) data `SectionRing` (a basis of `H⁰(2K) = L(A)`, independent products, the multiplication table from `q`-expansions), (M) with (F) data `MultIdent` per certificate (the record divisor maps to `U − V`, the evaluation rows are the jets along `U` and `V`), (F) the non-ordinary sources; the tables, jet rows and Hecke/diamond supports are computed data that Lean does not check (review S); `lem:mult` (Codex's `CanonicalRing.lean`, `Sieve.MultKer`), the quotient maps, the matrix assembly and the ranks of 498 certificates are kernel-checked (track S, `Sieve.records41_of`); the certificates come from fresh runs of the archive's audit scripts on `degree16/sources41.m` (the degree-16 matrices are not archived), reproducing the archive's counts and exceptions. Narrows the (F) record `Records41`. |
| `rep43` | data |  | the closed point of each census source at `43` |
| `census43` | M/F |  | (M/F) the census at `43` (`cube_fixed` from `frob2`, `deg_dia`/`A_dia` from `equiv`, the orbit fields by definition of `excOf`) |
| `rest43` | F |  | (F) the native-Magma fields `ss7`, `nc7` of `Records43`, verbatim (`Sieve.Records43Rest`) |
| `sieve43` | M, E, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), (E)+(M) and (M) with (F) data, (F): the inputs of track S's `lem:mult` certificates for the fields `single`, `pair8`, `mixed` of `records43`: (M) `PrincipalLink` (the abstract `HeckeF2.Principal` is principality in the function field `K` of `X₁(43)_{𝔽₂}`, `TauCeti.IsFunctionField (ZMod 2) K`, closed points = places), (E)+(M) with (F) data `SectionRing` (a basis of `H⁰(2K) = L(A)`, independent products, the multiplication table from `q`-expansions), (M) with (F) data `MultIdent` per certificate (the record divisor maps to `U − V`, the evaluation rows are the jets along `U` and `V`), (F) the non-ordinary sources; the tables, jet rows and Hecke/diamond supports are computed data that Lean does not check (review S); `lem:mult` (Codex's `CanonicalRing.lean`, `Sieve.MultKer`), the quotient maps, the matrix assembly and the ranks of 452 certificates are kernel-checked (track S, `Sieve.records43_of`); fresh runs on `degree16/sources43.m` as at `41`. Narrows the (F) record `Records43`. |
| `rep113` | data |  | the closed point of each census source at `113` |
| `census113` | M/F |  | (M/F) the census at `113` (`frob2` is `frob2`, `deg_dia`/`A_dia` from `equiv`, `exc_fix` from `fix.o8`, `o8_orbit` by definition of `excOf`) |
| `records113` | F |  | (F) the records of the sieve at `113` |
| `rep37` | data |  | the closed point of each census source at `37` |
| `census37` | M/F |  | (M/F) the census at `37` (`deg_dia` from `equiv`, the orbit fields by definition of `excOf`) |
| `sieve37` | M, E, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), (E)+(M) and (M) with (F) data, (F): the inputs of track S's `lem:mult` certificates for the whole record `records37`: (M) `PrincipalLink` (the abstract `HeckeF2.Principal` is principality in the function field `K` of `X₁(37)_{𝔽₂}`, `TauCeti.IsFunctionField (ZMod 2) K`, closed points = places), (E)+(M) with (F) data `SectionRing` (a basis of `H⁰(2K) = L(A)`, independent products, the multiplication table from `q`-expansions), (M) with (F) data `MultIdent` per certificate (the record divisor maps to `U − V`, the evaluation rows are the jets along `U` and `V`), (F) the non-ordinary sources; the tables, jet rows and Hecke/diamond supports are computed data that Lean does not check (review S); `lem:mult` (Codex's `CanonicalRing.lean`, `Sieve.MultKer`), the quotient maps, the matrix assembly and the ranks of 21 certificates are kernel-checked (track S, `Sieve.records37_of`). Narrows the (F) record `Records37` (narrowed, not removed). |
| `fix` | F |  | (F) the stabiliser facts of Table 7 at the census sources (`StabFixSrc`; Stage 2's `StabFix` for the orbits `excOf` is derived, `StabFixSrc.toStabFix`) |
| `heckeT` | structure |  | Abstract data (track A3): the Hecke correspondences `T_q` for odd `q` (over `ℚ`, on the core's `Pic p`, and over `𝔽₂`). |
| `heckeNew` | E | [`lem:hecke`](../paper/sections/05_local.tex#L69) | (E, M) track A3: the new facts of `lem:hecke` (`HeckeNew`), on the core's models. |
| `lift41` | F, M |  | (F) + (M) the explicit point behind `O₁₄` at `41` (`Lift41Src`: its reduction is source `79`; Stage 2's `Lift41` for the orbit is derived, `Lift41Src.toLift`) |
| `lift37` | F, M |  | (F) + (M) the explicit point behind the second `O₁₀` at `37` (`Lift37Src`: its reduction is source `12`, `audit11/stabilizers.log:12`) |
| `lift43` | F, M |  | (F) + (M) the explicit point behind `O₁₄` at `43` (`Lift43Src`: its reduction is source `91`, `degree16/lift43_14.log` line 2) |
| `rel` | E, E/O, M, F | [`lem:relD`](../paper/sections/02_notation.tex#L170) | (E), (E/O), (M), (F) (see the fields of `RelInputs10`) A5's relative inputs with `lem:relD` only at `(53, key53, 21, 1)` and no record at `61` (`RelInputs10`), over `Core3.stab`. |
| `fi` | E, F, M |  | (E), (E+F), (F), (M) (see the fields of `FIInputs11`) the formal-immersion inputs restricted to the keys used, with the record and premise at `(22, 61)` (`FIInputs11`). |
| `relDM` | E, M | [`lem:relD`](../paper/sections/02_notation.tex#L170) | (E)+(M), (M) the narrower inputs of `lem:relD` at `(53, key53, 21, 1)` as in Stage 3's `relDH`, with the three junk-convention fields `onL_iff`, `expand_w`, `mw_red` guarded by `RankCond` and `fF_zero` replaced by the inputs of the remark after `lem:relD` (`Comp.RelD53InputsM`, `Comp.FFZeroInputs`; `fF_zero` is proved, `Comp.fF_zero_of`, track M). Gives `relDH` (`Comp.Integration.relDH_of`). |
| `katoB` | E/O, M, F, E |  | (E/O)+(M)+(F) track J's Kato bundle with its premises derived from the core's single Kato input `kato4` (`Kato.KatoBundle4`, track K): per key the identifications (M) and, at the three keys with nontrivial `H`, the decomposition of `J_H` through the orbits with `orderOf χ ∣ [Δ:H]` ((E)/(M), classical) and `torsion_b` (E/O); at the four `H`-trivial keys `torsion_b` comes from the core's `heckeNew`. Replaces `fi.katoIn` (`KatoBundle4.toKatoBundle`). |
| `cusp53G` | data |  | labelling of the `26` rational cusps of `X₁(53)_{𝔽₂}` for track G's identification, a separate field from `rel.cusp53` (review G checked that G's convention is the same as track C's: equal jets, distinct order-0 jets, equal diamond matrices; both identifications use `rel.orb53`, so the two labellings have the same orbits) |
| `ident53G` | E/O, M, F |  | (E/O)+(M), with (F) data: the identification at `53` for the configurations `C_21` without a full orbit (track G, `Cert2.Ident53GH`: the jets `t D^k q_{j+1}` of `verify53_q3.py`, `t = (⟨10⟩ - 1)A₃`; `deg1` from the Stage 2 links); with the kernel theorem `G53.fi53` (Δ(53)-rotation checked in the kernel) it gives the record `FI53L7` (`Cert2.fi53L7_of`), finite evidence in Stage 2 (`degree21/verify53_q3.log` line 3). Logically equivalent to the record; the gain is kernel-checked linear algebra. |
| `link37` | M |  | (M) the Jacobian of the formal-immersion data at `key37` is the core's `J₁(37)` (track J, `Kato.FILink37`); with the core's `lem_finite_gen`, `strange_orders` (`37` is not strange) and `red_inj` it gives `premise37` (`Kato.premise37_of`) |
| `link53` | M |  | (M) the Jacobian of the formal-immersion data at `key53` is the core's `J₁(53)` (track J, `Kato.FILink53`); with the core's `lem_finite_gen`, `strange_orders` and `heckeNew` (`A₃` kills the torsion) it gives `premise53` (`Kato.premise53_of_core`), which also serves `relDH`. Semantic, not formal: review J built a `FILink53` from "t kills J at 53" (`e = j = 0`); `FILink37` is a genuine model link. |
| `p37` | E, F, M | [MSD, Section 5] | (data, (E) `[MSD, Section 5]`, (F)+(M)) track A5's `P37Inputs` over `Core3.stab`. |

## [`CuspData2`](Paper57/Stage4/Geom/Diamond.lean#L126)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Cusp` | data |  | the cusps of `X₁(p)` (closed points over `ℚ`) |
| `cdeg` | data |  | their degrees |
| `diaC` | data |  | the diamond operators on the cusps (the actual `⟨a⟩` for `p` prime `≥ 5`, `p ∤ a`; by convention the identity for `p ∣ a`, as the unguarded `Sieve.RedLink.red_dia` requires, see `Geom.redLink_tcModel_of`) |

## [`GeomCuspData`](Paper57/Stage4/Geom/GeomPoints.lean#L67)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `GCusp` | data |  | the geometric cusps |
| `ccl` | data |  | the closed cusp below a geometric cusp |
| `cgal` | data |  | the Galois action |
| `ncard` | M |  | (M) a closed cusp of degree `n` has exactly `n` geometric cusps |
| `ccl_gal` | M |  | (M) Galois preserves the closed cusp below a geometric cusp |
| `trans` | M |  | (M) Galois acts transitively on the geometric cusps of a closed cusp |

## [`GeomExtra2`](Paper57/Stage4/Geom/Diamond.lean#L146)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `gcdia` | data |  | the diamond operators on geometric cusps |
| `autOrd` | data |  | `#𝒪^×` for a CM curve |
| `CMIn` | data |  | the CM predicate of `X1Geom.CMIn` |

## [`X1GeomLinkBG`](Paper57/Stage4/Final4.lean#L44)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `cmF` | M, E | [`lem:CM`](../paper/sections/02_notation.tex#L31) | (M), (E) the narrower inputs of the automorphism step of `lem:CM` (track B's `CMInputs` with `cm_field` narrowed by track F, `Leaves.Bundles.CMInputsF`) |
| `silverberg` | E | [`lem:silverberg`](../paper/sections/02_notation.tex#L27), [PY, Section 1], [BC, Theorem 1.1] | (E) Silverberg's bound `lem:silverberg` (`[PY, Section 1]`, `[BC, Theorem 1.1]`), as in `X1GeomLink.silverberg` |

## [`CuspDiaLink`](Paper57/Stage4/Geom/Diamond.lean#L167)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ccl_gdia` | M (from the referencing field) |  | `⟨a⟩` on geometric cusps lies over `⟨a⟩` on closed cusps |
| `gcdia_mul` | M (from the referencing field) |  | `⟨ab⟩ = ⟨a⟩⟨b⟩` on geometric cusps |
| `gcdia_pm1` | M (from the referencing field) |  | `⟨±1⟩` is the identity on geometric cusps |

## [`X1Quot`](Paper57/Stage2/Global/Geom.lean#L355)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `X0` | structure |  | `X₀(p)` |
| `pi0` | structure |  | `X₁(p) → X₀(p) = X₁(p)/Δ(p)` |
| `XH` | structure |  | `X_H` |
| `piH` | data |  | `X₁(p) → X_H` on closed points |
| `piHg` | data |  | `X₁(p) → X_H` on geometric points |
| `gH` | data |  | an integer whose class generates `H ⊆ Δ(p)` |
| `rhoH` | structure |  | `X_H → X₀(p)` |

## [`X1QuotLink`](Paper57/Stage2/Global/Geom.lean#L377)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `X0_valid` | structure |  | closed points of `X₀(p)` and `X_H` are Galois orbits of geometric points |
| `XH_valid` | structure |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.XH p).Valid` |
| `pi0_valid` | structure |  | the quotient maps are morphisms over `ℚ` (cusps pull back to cusps) |
| `rhoH_valid` | structure |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.rhoH p).Valid` |
| `piH_valid` | structure |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → (Q.piHmap p).Valid` |
| `piH_orbit` | M (from the referencing field) |  | `X_H = X₁(p)/H` with `H = ⟨gH p⟩`: two geometric points of `X₁(p)` have the same image on `X_H` iff they lie in the same `H`-orbit |
| `pi0_dia` | M (from the referencing field) |  | `X₁(p) → X₀(p)` is invariant under the diamond operators (`X₀(p) = X₁(p)/Δ(p)`) |

## [`X1Pic`](Paper57/Stage2/Global/RankZero.lean#L38)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Pic` | data |  | the Picard group of `X₁(p)` over `ℚ` |
| `cls` | data |  | the class of a closed point (as a divisor over `ℚ`) |
| `pdeg` | data |  | the degree of a divisor class |
| `T2` | data |  | `T₂ x` for a closed point `x`: the effective divisor `∑_C (E/C, P mod C)` over `ℚ` |
| `T2P` | data |  | `T₂` on `Pic p` |
| `diaP` | data |  | `⟨a⟩` on `Pic p` |
| `c0` | data |  | a rational cusp `c₀` of `X₁(p)` |

## [`X1PicLink`](Paper57/Stage2/Global/RankZero.lean#L107)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `pdeg_cls` | M |  | (M) the class of a closed point has its degree |
| `T2_deg` | M |  | (M) `T₂` is a correspondence of degree `3 = 2 + 1` |
| `T2_cls` | M |  | (M) `T₂` on `Pic p` is induced by `T₂` on divisors |
| `dia_cls` | M |  | (M) `⟨a⟩` on `Pic p` is induced by `⟨a⟩` on closed points (only `a = 2` is used below; the general form fixes the meaning of `DiamondFinite`) |
| `dia_deg` | M |  | (M) `⟨a⟩` preserves degrees |
| `c0_deg` | M |  | (M) `c₀` is a rational point |
| `T2_c0` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [DKSS, remark after Proposition 2.4], [parent, Sections 1.5 and 2.4] | (E) `lem:torsion` c) for `q = 2` at the rational cusp `c₀`: `T₂ c₀ = c₀ + 2⟨2⟩c₀` as divisors (`[DKSS, remark after Proposition 2.4]`, `[parent, Sections 1.5 and 2.4]`, transported by the Atkin–Lehner involution as in the proof of `lem:torsion`) |

## [`X1PicDia`](Paper57/Stage2/Global/Finite.lean#L43)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `diaP_one` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ c : P.Pic p, P.diaP p 1 c = c` |
| `diaP_mul` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (c : P.Pic p), ¬ p ∣ a → ¬ p ∣ b → P.diaP p (a * b) c = P.diaP p a (P.diaP p b c)` |

## [`KatoCore4`](Paper57/Stage4/Kato/Model.lean#L145)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `N` | structure |  | Abstract data: the newform decomposition of `J₁(p)` (see `NewformData`) |
| `model` | E, M | [kato, Corollary 14.3] | (E) Kato `[kato, Corollary 14.3]` once, with (M) the isogeny decomposition of `J₁(p)` and the diamond action on it, and (M, definition) the meaning of `IsStrange` (`KatoModel`) |
| `J1_rec` | F | [DKSS, Proposition 3.1] | (F) at `p ∈ {41, 47, 59, 71}` the newforms of weight `2` and level `p` with trivial character have `L(f, 1) ≠ 0`. Computation: the archive's `degree09/common/winding_probe.m` (sha256 `46f61f69c8ddbdda0bb734d43d4ff9a1e9490381364da1cd9d19875ad6f8cd01`, archive `Sd` 93f8f91), rerun unchanged with Magma V2.30-1 by `scripts/stage4/K/run_winding.sh`: for every even character `χ` modulo `p` the winding submodule (the Hecke span of the winding element, which is the part with `L(f, 1) ≠ 0`) of the cuspidal sign-`1` modular symbols of weight `2` and character `χ` is the whole space; for `χ = 1` `logs/stage4/K/winding_{41,47,59,71}.log` line 1 (`WINDING N=41 order=1 conductor=1 relative_dimension=3 winding_dimension=3`, and `4 = 4`, `5 = 5`, `6 = 6` at `47, 59, 71`, the genera of `X₀(p)`), and `bad_orders=[]` for all characters (line `WINDING_FINAL`, `total_dimension = genus = 51, 70, 117, 176`). Independent cross-check (not part of the record): the LMFDB lists `15` newform orbits at these levels, all of analytic rank `0`, with dimensions adding up to the genus (`scripts/stage4/K/lmfdb_crosscheck.py`, `logs/stage4/K/lmfdb_crosscheck.log`, `LMFDB_CROSSCHECK PASS`). The other characters are not needed here: `41, 47, 59, 71` are not strange (`strange_orders`), so their orbits have `L(f, 1) ≠ 0` by `lzero_char`. The paper cites `[DKSS, Proposition 3.1]` (p. 279 of the local copy `DKSS.pdf`: "This is [Conrad et al. 2003, Proposition 6.2.1]", the rank-zero primes; CES, a computation of the same kind with Kato's theorem, is UNVERIFIED in a local copy). Positive controls (after review K): the same script reports the characters with `L(f, 1) = 0` at `37` (`bad_orders=[ 1 ]`), `43` (`[ 1 ]`) and `61` (`[ 1, 6 ]`, the strange character of order `6`) (`logs/stage4/K/winding_{37,43,61}.log`). |

## [`X1PicComm`](Paper57/Stage2/Global/DS41.lean#L29)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `T2_dia` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (c : P.Pic p), ¬ p ∣ a → P.T2P p (P.diaP p a c) = P.diaP p a (P.T2P p c)` |
| `dia_dia2` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a : ℕ) (c : P.Pic p), ¬ p ∣ a → P.diaP p a (P.diaP p 2 c) = P.diaP p 2 (P.diaP p a c)` |

## [`ClosedInputs`](Paper57/Stage3/Lemmas/Closed.lean#L111)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `link` | M, E |  | (M), (E), see `FnCurve.Link` (with `gon p = gon_ℚ X₁(p)`) |
| `lin_equiv` | M |  | (M) equality of the classes of two effective divisors over `ℚ` in `Pic p` is linear equivalence over `ℚ` (`X₁(p)` has a rational point, so `Pic(X₁(p))(ℚ)` is the group of divisors over `ℚ` modulo principal divisors of functions in `ℚ(X₁(p))`) |

## [`F2Model`](Paper57/Stage2/Sieve/Divisors.lean#L44)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Pt` | data |  | all the closed points of `X₁(p)_{𝔽₂}`, including the `𝔽₂`-rational cusps |
| `kind` | data |  | the kind of a closed point |
| `deg` | data |  | the degree `[𝔽₂(y) : 𝔽₂]` of a closed point |
| `dia` | data |  | the diamond operator `⟨a⟩` acting on closed points (for `a` prime to `p`) |

## [`RedModel`](Paper57/Stage2/Sieve/Reduction.lean#L36)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `red` | data |  | the reduction of the closed point `x` of `X₁(p)` over `ℚ`: an effective divisor of degree `[ℚ(x) : ℚ]` on `X₁(p)_{𝔽₂}` (the closure of `x` in the smooth model over `ℤ_{(2)}`, intersected with the special fibre) |

## [`RedLink`](Paper57/Stage2/Sieve/Reduction.lean#L44)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `red_deg` | M |  | (M) specialisation preserves degree: `deg red x = [ℚ(x) : ℚ]` (the closure of `x` is finite and flat over `ℤ_{(2)}` of degree `[ℚ(x) : ℚ]`) |
| `red_dia` | M |  | (M) specialisation commutes with the diamond operators (they extend to automorphisms of the smooth model) |

## [`RatCusps`](Paper57/Stage2/Global/Subcover.lean#L38)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `IsRat` | data |  | `c` is a rational cusp |

## [`RatCuspLink`](Paper57/Stage2/Global/Subcover.lean#L44)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rat_cusp` | M (from the referencing field) |  | rational cusps are cusps |
| `rat_deg` | M (from the referencing field) |  | rational cusps have degree `1` |
| `rat_dia` | M (from the referencing field) |  | `Δ(p)` permutes the rational cusps |
| `rat_free` | M (from the referencing field) |  | `Δ(p)` acts freely on the rational cusps |
| `dia_noncusp` | M (from the referencing field) |  | the diamond operators (automorphisms) map non-cuspidal points to non-cuspidal points |
| `lift` | M (from the referencing field) |  | every `𝔽₂`-rational cusp of `X₁(p)_{𝔽₂}` is the reduction of a rational cusp |

## [`X1RedPic`](Paper57/Stage2/Global/Subcover.lean#L65)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `PicF` | data |  | the Picard group of `X₁(p)_{𝔽₂}` |
| `clsF` | data |  | the class of a closed point of `X₁(p)_{𝔽₂}` |
| `redP` | data |  | reduction modulo `2` of divisor classes (via the smooth model over `ℤ_{(2)}`) |

## [`X1RedPicLink`](Paper57/Stage2/Global/Subcover.lean#L81)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `redP_cls` | M |  | (M) the reduction of the class of `x` is the class of the reduction `x̄` |
| `red_inj` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [NNWZZ, Theorem 1.6] | (E) `lem:torsion` d) (`[NNWZZ, Theorem 1.6]`): reduction modulo `2` is injective on `J₁(p)(ℚ)_tors` |

## [`XH2`](Paper57/Stage2/Global/Subcover.lean#L94)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Pt` | data |  | closed points of `(X_H)_{𝔽₂}` |
| `kind` | data |  | their kind |
| `deg` | data |  | their degree over `𝔽₂` |
| `red` | data |  | reduction of a closed point of `X_H` over `ℚ` (an effective divisor) |
| `pi` | data |  | the quotient map modulo `2` on closed points |

## [`XH2LinkB`](Paper57/Stage3/Lemmas/SubcoverMod.lean#L25)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `deg_pos` | M |  | (M) closed points have positive degree |
| `red_deg` | M |  | (M) reduction preserves degree |
| `red_over` | M | [LL, Corollary 4.10] | (M) reduction commutes with `X₁(p) → X_H` (`[LL, Corollary 4.10]`) |
| `above_rat` | M |  | (M) the points above the reductions of the rational cusps of `X_H` are the `𝔽₂`-rational cusps |
| `fd` | structure |  | data: for a non-cuspidal closed point `z` of degree `j`, the moduli data `(E(𝔽̄_q), P, εF, b, t)` over `𝔽_q`, `q = 2^j` (junk at the cusps) |
| `fd_valid` | M, E |  | (M) moduli interpretation and (E) `ψ² - tψ + q = 0`, `deg(m - nψ) ≥ 0`, see `FrobPt.Valid` (with `H̃` the subgroup of order `2h` of `(ℤ/p)^×`) |
| `cusp_deg` | M |  | (M) the degree of the non-rational cusps (as in `XH2Link.cusp_deg`) |

## [`CorBoundInputs4`](Paper57/Stage3/Final.lean#L547)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `WindIndep` | data |  | Abstract datum: `WindIndep p m` (as in `CorBoundInputs.WindIndep`: `T₁e, …, T_m e` are linearly independent in `𝕋e / 2𝕋e` for `J₀(p)`). |
| `intersectionIn` | E, M | [`lem:intersection`](../paper/sections/04_global.tex#L12), [DKSS, Lemma 6.7], [DKSS, Definition 6.5] | (E), (M) the narrower inputs of `lem:intersection` for `ℓ = 2` (track D, `Intersection.IntersectionInputs`: (E) `[DKSS, Lemma 6.7]`, `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)`, the relation after `[DKSS, Definition 6.5]`, integrality of the intersection pairing; (M) the meaning of `WindIndep`). Replaces the field `intersection`, category E/O (`Intersection.intersection_of`). |
| `dyadicH` | E, M | [`lem:dyadic`](../paper/sections/04_global.tex#L38), [`prop:dyadic`](../paper/sections/04_global.tex#L53) | (E), (M) the narrower inputs of `prop:dyadic` (track B's `Onecusp.DyadicInputsB` with `lem:dyadic` narrowed by track D, `Narrow.DyadicInputsD`: (E) Raynaud, the perfect pairing, Parent's cotangent formula; (M) coordinates and formal functions; the linear algebra over `ℤ₂` is proved). Replaces Stage 2's field `dyadic` (`Onecusp.dyadic_ofB`, `DyadicInputsD.toB`). |
| `hasse` | E |  | (E) Hasse's bound and the supersingular traces over `𝔽_{2^f}` (`HasseWaterhouse2`). |

## [`NonstrangeInputsH`](Paper57/Stage3/Final2/NonstrangeH.lean#L311)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `M` | structure |  | Abstract data: the spaces of modular symbols over `ℂ` (as `NonstrangeInputs.M`). |
| `strange_def` | M | [DSt, Definition 5.1 (1), (2)] | (M, definition) as `NonstrangeInputs.strange_def` (`[DSt, Definition 5.1 (1), (2)]`). |
| `proj_hecke` | E/M | [Me94, §2.3] | (E/M) as `NonstrangeInputs.proj_hecke` (`[Me94, §2.3]`). |
| `proj_cusp` | E | [Me94, §2.5, Proposition 14] | (E) as `NonstrangeInputs.proj_cusp` (`[Me94, §2.5, Proposition 14]`). |
| `manin` | E | [Me94, §2.1, Proposition 10], [DS05, Proposition 5.10.1, Theorem 5.10.2] | (E) as `NonstrangeInputs.manin` (`[Me94, §2.1, Proposition 10]`, `[DS05, Proposition 5.10.1, Theorem 5.10.2]`). |
| `run` | structure |  | Abstract data: the computation over `𝔽_q` for the pair `(p, n)` (as `NonstrangeInputs.run`). |
| `record` | F |  | (F) as `NonstrangeInputs.record` (`scripts/stage3/E/check_records.py`, `logs/stage3/E/check_records.log`). |
| `intData` | structure |  | Abstract data: the ambient integral model for the pair `(p, n)` and the character `χ` (see `IntData`). |
| `intLink` | M, E |  | (M), (E) the narrower inputs of the ambient integral models (see `IntLink`), for every even character `χ` of order `n` (the Galois conjugacy of these characters is not a separate input, as in `reduction`). Replaces, with the proved `integralModel_of`, track E's field `NonstrangeInputs.reduction` (category M+O). |

## [`HeckeF2`](Paper57/Stage2/Sieve/Divisors.lean#L109)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `A` | data |  | `A_q` acting on divisors of `X₁(p)_{𝔽₂}` |
| `Principal` | data |  | the divisor is principal on `X₁(p)_{𝔽₂}` |

## [`F2DiaLink`](Paper57/Stage2/Stab/Core.lean#L517)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `dia_one` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, F.dia 1 y = y` |
| `dia_mul` | M (from the referencing field) |  | `∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (a b : ℕ) (y : F.Pt p), ¬ p ∣ a → ¬ p ∣ b → F.dia (a * b) y = F.dia a (F.dia b y)` |
| `dia_mod` | M (from the referencing field) |  | `⟨a⟩` depends only on `a mod p` |

## [`Frob2InputsC`](Paper57/Stage3/Leaves/CuspFrob.lean#L112)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `cl_surj` | M |  | (M) as `Frob2Inputs.cl_surj` |
| `cl_frob` | M |  | (M) as `Frob2Inputs.cl_frob` |
| `cl_gdia` | M |  | (M) as `Frob2Inputs.cl_gdia` |
| `ss_frob` | E | [NajmanBounds, Lemma 3.2] | (E) as `Frob2Inputs.ss_frob` (`[NajmanBounds, Lemma 3.2]`) |
| `cusp` | E, M |  | (E), (M) the narrower inputs of `cusp_frob` (`Frob2CuspInputs`) |

## [`F2Equiv`](Paper57/Stage3/Unify/Census.lean#L186)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `deg_dia` | M |  | (M) `⟨a⟩` preserves the degree of a closed point |
| `kind_dia` | M |  | (M) `⟨a⟩` preserves the kind of a closed point |
| `dia_neg` | M |  | (M) `⟨-1⟩` acts trivially on closed points |
| `A_dia` | M |  | (M) `A_q` commutes with `⟨a⟩` on divisors. Junk convention (review A, should-fix 1): `H.A q` is the reduction of `A_q` only for odd primes `q ≠ p` (`HeckeNewCore.A_def`); for every other `q` (`q = 2`, `q = p`, `q` composite, `q = 0`) the paper does not define `A_q`, `H.A q` is unconstrained data, and the field holds with the convention `H.A q := 0`. All uses of `H.A` in `Stage2/` and `Stage3/Unify/` are at a variable `q`. |
| `principal_dia` | M |  | (M) the push-forward along the automorphism `⟨a⟩` of a principal divisor is principal, and conversely |

## [`Census53Link`](Paper57/Stage2/Sieve/Sieve53.lean#L104)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `rep_kind` | M/F |  | (M/F) source `ssIdx = 27` is supersingular, every other source is ordinary |
| `complete` | M/F |  | (M/F) census completeness: every closed point of degree `≤ 21` which is not an `𝔽₂`-rational cusp is in the `Δ(53)`-orbit of a source |

## [`Records53`](Paper57/Stage2/Sieve/Sieve53.lean#L126)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `single` | F |  | (F) single-point records |
| `pair` | F |  | (F) pair records (all relative positions) |

## [`OrdCensusCore`](Paper57/Stage3/Unify/Census.lean#L383)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `rep_kind` | M/F |  | (M/F) every source is ordinary |
| `complete` | M/F |  | (M/F) census completeness: every closed point of degree `≤ dmax` which is not an `𝔽₂`-rational cusp is a census point |

## [`OrdRecords`](Paper57/Stage2/Sieve/OrdSieve.lean#L98)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `recs` | F |  | (F) every reduction of a recorded type made of census points is excluded by the sieve |

## [`MixCensusCore`](Paper57/Stage3/Unify/Census.lean#L324)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `complete_ord` | M/F |  | (M/F) ordinary census: every ordinary closed point of degree `≤ dmax` is a census point, of one of the ordinary degrees of the census |
| `complete_non` | M/F |  | (M/F) Table 5: every supersingular point and non-rational cusp of degree `≤ dmax` has a `(kind, degree)` listed in Table 5 at `p` |

## [`MixRecords`](Paper57/Stage2/Sieve/MixSieve.lean#L64)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `recs` | F |  | (F) pure ordinary types (`α = ⟨a⟩ - 1`, `σ = ⟨a⟩` the archive's generator) |
| `d2recs` | F, M |  | (F) + (M) ordinary parts of the mixed types, with `α = ⟨2⟩ - 1`. The archive's `σ` (`DiamondMatrix` of `DiamondRoot = r`) acts on points as `⟨r⟩⁻¹`, so it computed `(⟨2⟩⁻¹ - 1) A₃ Z_ord` (`σ^{log_σ 2} - 1` in `degree18..22/mixed_sieve.py`, `mixed_new_sieve.py` line 66), and at 73 in the folder `degree16` `σ⁴ - 1 = ⟨b⟩ - 1` with `⟨b⟩ = ⟨5⟩⁻⁴`, a generator of the subgroup of order 9 generated by `⟨2⟩` (`degree16/mixed_sieve.py` lines 94–96). The field states `(⟨2⟩ - 1) A₃ Z_ord`; passing from the archived divisor to this one is an (M) step: `⟨2⟩⁻¹ - 1 = -⟨2⟩⁻¹(⟨2⟩ - 1)`, and for `⟨b⟩ = ⟨2⟩^k`, `k` prime to the order, `⟨b⟩ - 1` and `⟨2⟩ - 1` are multiples of each other in `ℤ[Δ(p)]`; principality is invariant under the diamond operators and under negation, and sums of principal divisors are principal. So this field is (F) + (M). |

## [`Census61Src`](Paper57/Stage3/Unify/Exc.lean#L98)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 22` |
| `complete_non` | M/F |  | (M/F) Table 5 at `61` in degree `≤ 22` |

## [`Records61`](Paper57/Stage2/Sieve/Sieve61.lean#L63)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `recs` | F |  | (F) pure ordinary types other than `(O₂₀)` (`Level61.types`) |
| `o20rec` | F, M |  | (F) + (M) `(O₂₀)` outside the orbit of source `2921`. Provenance: the sieve outcome at the degree-20 sources of 61 (run in the folder `degree21` together with the degree-21 sources) is asserted by `degree21/verify_coverage.py` lines 126–131 (the only exception is `(2921, 20, 6, 'ZERO_DIVISOR')`, all other results `NONPRINCIPAL`), and `degree21/independent_rank_checks.json` entry 24 records `5010 = 1763 + 3249 - 2` full-rank matrices (all sources of degrees 20, 21 at 61 except `SS₂₀` and source `2921`). The ledger entry `Level61.o20` (`degree21/support_coverage.json`, case 93) is the ledger's description of the exception, not a sieve record. |

## [`Census97Link`](Paper57/Stage2/Sieve/Sieve97.lean#L24)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 22` |
| `complete_non` | M/F |  | (M/F) Table 5 at `97` in degree `≤ 22` |

## [`Records97`](Paper57/Stage2/Sieve/Sieve97.lean#L41)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `recs` | F |  | (F) pure ordinary types |

## [`Census41Src`](Paper57/Stage3/Unify/Exc.lean#L74)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 16` |
| `complete_non` | M/F |  | (M/F) Table 5 at `41` in degree `≤ 16` |

## [`Records41Rest`](Paper57/Stage4/Sieve/Records41.lean#L48)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ss` | F |  | (F, with the `Δ(41)`-symmetry of the two points) `SS₅`, `2SS₅`, `3SS₅`: `A₃ Z` is not principal (`audit11/supersingular41.log`, `audit11/P41_NC5_clean.log`, `degree15/exceptional41.log`) |
| `nc` | F |  | (F, with the symmetry) `NC₁₀`, `NC₁₀ + SS₅`: `A₃ Z` is not principal (`audit11/P41_cusps.log`, `degree15/exceptional41.log`) |

## [`Sieve41Inputs`](Paper57/Stage4/Sieve/Records41.lean#L61)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `K` | data |  | the function field of `X₁(41)_{𝔽₂}` |
| `hK` | E, M |  | (E)+(M) `K` is an algebraic function field over `𝔽₂` |
| `pt` | data |  | the places of `K` corresponding to the closed points of the Stage 2 model |
| `link` | M |  | (M) the meaning of `Principal` at `41` |
| `A` | data |  | the divisor of the line bundle `2K` |
| `s` | data |  | the basis of `H⁰(X₁(41)_{𝔽₂}, 2K)` of the audit scripts (`s i`, `i < 150`) |
| `p` | data |  | the product basis (`p k`, `k < 350`) |
| `ring` | E, M, F |  | (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L41.T`, `audit11/full_sieve.py` function `tensor` on the regenerated `units_data.m`; Sturm bound `560 < 1300`) |
| `ident` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `A₃ x_i` for its source `i` (`d16/full41/sieve.json` of the fresh run, entries `positive_support`, `negative_support`) |
| `identm` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each mixed-sieve certificate is the `lem:mult` certificate of `(⟨a⟩² - 1) A₃ x_i` for its source `i`, for some generator `⟨a⟩` of `Δ(41)` (`d16/full41/sieve_mixed.json`) |
| `identp` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), for one generator `σ = ⟨a⟩` of `Δ(41)` (the archive's `σ = ⟨r⟩⁻¹`), each pair certificate `((i, j, d), C)` is the `lem:mult` certificate of `A₃ (x_i + σ^d x_j)` (`d16/full41/sieve_pair.json`) |
| `rep1_ss` | F |  | (F) source `1` is the supersingular point `SS₅` (`degree16/sources41.m`, first record: ordinary flag `false`; `Level41.ssSrc`) |

## [`Census43Src`](Paper57/Stage3/Unify/Exc.lean#L85)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 16` |
| `complete_non` | M/F |  | (M/F) Table 5 at `43` in degree `≤ 16` |

## [`Records43Rest`](Paper57/Stage4/Sieve/Records43.lean#L46)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ss7` | F |  | (F, with the `Δ(43)`-symmetry of the three points) one `SS₇`: `(⟨3⟩ - 1) A₃` is not principal (`audit11/supersingular43.log`, `a = 3`, `q = 3`; this native Magma check uses `DiamondOperator(X,3,·)`, i.e. `⟨3⟩` itself, so no conversion of the operator) |
| `nc7` | F | [`lem:torsion`](../paper/sections/02_notation.tex#L64) | (F, with the symmetry and the cusp formula of `lem:torsion` c)) one `NC₇`: `(⟨3⟩ - 1) A₃ c = 2(2⟨3⟩c - ⟨9⟩c - c)` is not principal (`degree13/cusp43.log`) |

## [`Sieve43Inputs`](Paper57/Stage4/Sieve/Records43.lean#L58)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `K` | data |  | the function field of `X₁(43)_{𝔽₂}` |
| `hK` | E, M |  | (E)+(M) `K` is an algebraic function field over `𝔽₂` |
| `pt` | data |  | the places of `K` corresponding to the closed points of the Stage 2 model |
| `link` | M |  | (M) the meaning of `Principal` at `43` |
| `A` | data |  | the divisor of the line bundle `2K` |
| `s` | data |  | the basis of `H⁰(X₁(43)_{𝔽₂}, 2K)` of the audit scripts (`s i`, `i < 168`) |
| `p` | data |  | the product basis (`p k`, `k < 392`) |
| `ring` | E, M, F |  | (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L43.T`, `audit11/full_sieve.py` function `tensor` on the regenerated `units_data.m`; Sturm bound `616 < 1300`) |
| `ident` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `(⟨a⟩ - 1) A₃ x_i` for its source `i`, for some `a` prime to `43` (the archive's `σ = ⟨r⟩⁻¹`; `d16/full43/sieve.json` of the fresh run, entries `positive_support`, `negative_support`) |
| `identm` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each mixed-sieve certificate is the `lem:mult` certificate of `(⟨a⟩³ - 1) A₃ x_i` for its source `i`, for some `⟨a⟩` of order `21` in `Δ(43)` (`d16/full43/sieve_mixed.json`) |
| `identp` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), for one generator `σ = ⟨a⟩` of `Δ(43)` (the archive's `σ = ⟨r⟩⁻¹`), each pair certificate `((i, j, d), C)` is the `lem:mult` certificate of `(σ - 1) A₃ (x_i + σ^d x_j)` (`d16/full43/sieve_pair.json`) |
| `ss_src` | F |  | (F) sources `1, 64, 65` are supersingular (`degree16/sources43.m`: ordinary flag `false`; `Level43.ssSrc`) |

## [`Census113Src`](Paper57/Stage3/Unify/Exc.lean#L107)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 22` |
| `complete_non` | M/F |  | (M/F) Table 5 at `113` in degree `≤ 22` |

## [`Records113`](Paper57/Stage2/Sieve/Sieve113.lean#L71)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `single` | F |  | (F) one ordinary point outside the exceptional orbit (`degree16/verify_coverage.py:28`, the ledger `degree22/support_coverage.json` cases 354–371) |
| `pair` | F |  | (F) two ordinary points, not both in the exceptional orbit (`degree16/verify_coverage.py:39`: the only pair exceptions are pairs of source `2`; ledger cases 346–350, 355) |
| `d2` | F, M |  | (F) + (M) the ordinary part of `O_k + SS₇`, `11 ≤ k ≤ 15`, with `α = ⟨2⟩ - 1` (ledger cases 356–364, "delta2 ordinary obstruction; SS7 term fixed"). The archive computed `(⟨2⟩⁻¹ - 1) A₃ x` (its `σ`, the `DiamondMatrix` of `DiamondRoot = r`, acts as `⟨r⟩⁻¹` on points; `σ^{log_σ 2} - 1`, `mixed_new_sieve.py` line 66); the passage to `(⟨2⟩ - 1) A₃ x = -⟨2⟩((⟨2⟩⁻¹ - 1) A₃ x)` uses that principality is invariant under the diamond operators and under negation (M). |
| `gen2ss` | F |  | (F) generic `O₈ + 2SS₇` (`degree22/generic113_mixed_verified.json`, 10 positions) |
| `genNC` | F |  | (F) generic `O₈ + NC₁₄` (`degree22/generic113_mixed_verified.json`, 4 positions) |
| `exc2ss` | F |  | (F) the `SS₇`-pair part of exceptional `O₈ + 2SS₇` with `α = σ⁷ - 1`, which kills the exceptional `O₈` (`degree22/ss_pair113_sieve.py`, `degree22/local_coverage_verified.json`: `extra_SS_pair113_matrices = 3`) |

## [`Census37Src`](Paper57/Stage3/Unify/Exc.lean#L63)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rep_deg` | M/F |  | (M/F) the degree of the closed point of source `i` is its census degree |
| `complete_ord` | M/F |  | (M/F) ordinary census in degree `≤ 11` |
| `complete_non` | M/F |  | (M/F) Table 5 at `37` in degree `≤ 11` (only `SS₉`) |

## [`Sieve37Inputs`](Paper57/Stage4/Sieve/Records37.lean#L44)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `K` | data |  | the function field of `X₁(37)_{𝔽₂}` |
| `hK` | E, M |  | (E)+(M) `K` is an algebraic function field over `𝔽₂` |
| `pt` | data |  | the places of `K` corresponding to the closed points of the Stage 2 model |
| `link` | M |  | (M) the meaning of `Principal` at `37` |
| `A` | data |  | the divisor of the line bundle `2K` (twice a canonical divisor) |
| `s` | data |  | the archive's basis of `H⁰(X₁(37)_{𝔽₂}, 2K)` (`s i` for `i < 117`) |
| `p` | data |  | the archive's product basis in `H⁰(X₁(37)_{𝔽₂}, 4K)` (`p k` for `k < 273`) |
| `ring` | E, M, F |  | (E)+(M), with (F) data (review S: the table is computed data that Lean does not check), basis, independence and multiplication table (`L37.T`, recomputed by `scripts/stage4/S/full_sieve_export.py 37` from the regenerated `units_data.m`; archive function `tensor` of `audit11/full_sieve.py`, Sturm bound `456 < 1300`) |
| `ident` | M, F | [`lem:mult`](../paper/sections/02_notation.tex#L125) | (M), with (F) data (review S: the jet rows and supports are computed data that Lean does not check), each certificate is the `lem:mult` certificate of `(⟨a⟩ - 1) A₃ x_i` for its source `i` (`audit11/full37/sieve.json`, entries `positive_support`, `negative_support`, `F`, `H`; evaluation rows recomputed by `full_sieve_export.py`) |
| `rep4_ss` | F |  | (F) source `4` is the supersingular point `SS₉` (`audit11/sources37.m:41`: ordinary flag `false`; `audit11/certify_audit.py:56`) |

## [`StabFixSrc`](Paper57/Stage3/Unify/Exc.lean#L159)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `o6` | F |  | (F) source `1` at `37` (`O₆`) is fixed by `⟨8⟩` |
| `o9` | F |  | (F) source `5` at `37` (`O₉`) is fixed by `⟨4⟩` |
| `o10a` | F |  | (F) source `13` at `37` (the first `O₁₀`) is fixed by `⟨6⟩` |
| `o12_43` | F |  | (F) source `29` at `43` (`O₁₂`) is fixed by `⟨37⟩` |
| `o15_43` | F |  | (F) sources `207`, `221` at `43` (`O₁₅`) are fixed by `⟨37⟩` |
| `o20_61` | F |  | (F) source `2921` at `61` (`O₂₀`) is fixed by `⟨3⟩` and has degree `20` |
| `o8` | F |  | (F) source `2` at `113` (the exceptional `O₈`) is fixed by `⟨40⟩` |
| `gen8` | F |  | (F) source `3` at `113` (the generic `O₈`, orbit `28`) is fixed by `⟨128⟩` |

## [`HeckeOps`](Paper57/Stage2/Hecke/Lemma.lean#L82)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Tq` | data |  | `T_q x` for a closed point `x` of `X₁(p)` over `ℚ` |
| `TqP` | data |  | `T_q` on `Pic p` |
| `TqF` | data |  | `T_q y` for a closed point `y` of `X₁(p)_{𝔽₂}` |

## [`HeckeNewCore`](Paper57/Stage3/Unify/Census.lean#L419)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `c0_rat` | M |  | (M) the rational point `c₀` of track C's `X1Pic` is a rational cusp |
| `Tq_cls` | M |  | (M) `T_q` on `Pic p` is induced by `T_q` on divisors (as track C's `T2_cls`) |
| `A_def` | M |  | (M, the meaning of track A's `H.A`) `H.A q` is `A_q = T_q - 1 - q⟨q⟩` on divisors of `X₁(p)_{𝔽₂}`: `H.A q y = T_q y - y - q⟨q⟩y` for a closed point `y` |
| `red_Tq` | M |  | (M) reduction modulo `2` commutes with `T_q` (`q` odd, `q ≠ p`: the two degeneracy maps `X₁(p; q) → X₁(p)` are finite and flat over `ℤ_{(2)}`, also at the cusps, so pull-back and push-forward of divisors commute with specialisation; review A3, W1) |
| `principal_of_cls` | M |  | (M, the meaning of `Principal`) a divisor of `X₁(p)_{𝔽₂}` whose class in `Pic(X₁(p)_{𝔽₂})` is `0` is principal |
| `torsion_b` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [katz, Appendix] | (E) `lem:torsion` b) for odd `q` (`H` trivial): for an odd prime `q ≠ p`, `A_q = T_q - 1 - q⟨q⟩` kills `J₁(p)(ℚ)_tors` (Eichler–Shimura and `[katz, Appendix]`). `P.J p`, the classes of degree `0` in `Pic p`, is `J₁(p)(ℚ)` because `X₁(p)` has the rational point `c₀` (review A3, W5). |
| `Tq_rat` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [DKSS], [parent] | (E) `lem:torsion` c) at the rational cusps, odd `q ≠ p`: `T_q c = c + q⟨q⟩c` as divisors (`[DKSS]`, remark after Proposition 2.4, `[parent]`, Sections 1.5 and 2.4; checked numerically by review A3, S1) |

## [`RelInputs10`](Paper57/Stage3/Final.lean#L239)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `RD` | structure |  | Abstract data: the quotient `Y = X₁(53)/⟨10⟩`, `π^*`, `Y → X₀(53)`, the rank condition. |
| `link` | M |  | (M) `Y`, `Y → X₀(p)` are valid, `π^*` of a cusp is supported on cusps, at `(53, key53)` only (`RelLinkAt`). |
| `orb53` | data |  | the two orbits of `⟨10⟩` on the `𝔽₂`-rational cusps of `X₁(53)_{𝔽₂}` |
| `cusp53` | data |  | the labelling `k ↦ ⟨g⟩^k c₀` of the `26` rational cusps of `X₁(53)_{𝔽₂}` (track C) |
| `ident53` | E/O, M, F | [`lem:relD`](../paper/sections/02_notation.tex#L170) | (E/O)+(M), with (F) data: the identification of the cotangent matrices at `53` with the explicit vectors of track C, including the matrix form of the rank condition of `lem:relD` (`Cert.Ident53`; the vectors are exported from the archive, `data/stage3/C/`); with the kernel theorems `R53.cotKer_orb`, `R53.cotKer_ss` it gives the records `Rec53` (`Cert.rec53_of`), finite evidence in Stage 2 (`degree21/verify53_q3.log` lines 2–3). Logically equivalent to the record (its antecedent is a kernel theorem); the gain is that the finite linear algebra is kernel-checked (review C). |
| `Y2` | structure |  | Abstract data: the quotient `Y = X₁(p)/⟨2⟩`, over the core's `X₀(p)` (`Quot2Data`; Stage 2's `Q2 : X1Quot` with its own `X₀(p)`, and the field `gH2`, are no longer needed: `H = ⟨2⟩` holds by definition in `Y2.toQuot`). |
| `link2` | M |  | (M) the facts about `Y` (`Quot2Link`; the `X₀(p)` part of `X1QuotLink` is the core's). |
| `lemYIn` | E, M, E/O | [`lem:CM`](../paper/sections/02_notation.tex#L31), [`lem:Y73`](../paper/sections/06_exceptions.tex#L69), [`lem:Y89`](../paper/sections/06_exceptions.tex#L81), [`lem:closed`](../paper/sections/02_notation.tex#L96), [`lem:finite`](../paper/sections/02_notation.tex#L56), [NajmanVukorepa, §9.4], [Silverman, §III.8], [Stevens, TAMS 291 (1985)] | (E), (M) the narrower inputs of `lem:Y73` and `lem:Y89` on `Y2.toQuot` (track B, `LemYInputs`, with the Weil-pairing step of `lem:Y89` narrowed by track D, `Narrow.LemYInputsD`: `lem:Y73` with `lem:finite` for `J_Y` and the Frobenius action on the cusps (category O in track B, narrowed by track F), `lem:closed` on `Y` and the moduli step proved; `lem:Y89` with (E) `[NajmanVukorepa, §9.4]`, (E) the Weil pairing `[Silverman, §III.8]`, (E/O) `lem:CM` for `(E/C, Q)`, (M) the moduli interpretation). `lem:finite` for `J_Y`, the Frobenius action on the cusps and `lem:CM` in the Weil step narrowed by track F, `LemYInputsF`: derived from the core's `lem_finite_gen` with (M) `π_*π^* = 9` and (E) `J_Y(ℚ)[9]` finite, (E)+(M) [Stevens, TAMS 291 (1985)], and the core's `lem:CM`). Replaces A's field `lemY`, category O (`lemY_of`, `LemYInputsF.toD`, `LemYInputsD.toLemYInputs`). |

## [`FIInputs11`](Paper57/Stage4/Final4.lean#L250)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `FD` | structure |  | Abstract data: the curves `X_H`, `π_*`, the specialisation, `FormalImm`, `J_H`, `t` (A4's `FIData`; only the keys of `fiKeys` are constrained). |
| `link` | M |  | (M) specialisation commutes with `π_*`; `π` respects cusps and non-cusps (`FILinkAt`), at the keys of `fiKeys` only (review A4, S6). |
| `monoIn` | M | [`lem:fi`](../paper/sections/02_notation.tex#L144) | (M) the narrower inputs of the remark after `lem:fi` (track B, `FIMonoB.FIMonoInputs`: `FormalImm` is the surjectivity of a restriction map, and restrictions are surjective and transitive). Replaces A's field `mono`, category O (`FIMonoB.fiMono_of`, then `FIMono.toAt`). |
| `fibIn` | E, M | [`lem:fi`](../paper/sections/02_notation.tex#L144), [DKSS, Lemma 4.2] | (E), (M) the narrower inputs of `lem:fi` b) at the keys of `fiKeys` (track D, `FIbRelD.FIbInputs`: (E)+(M) `lem:fi` a) `[DKSS, Lemma 4.2]`, with the formal-immersion hypothesis as the surjectivity of the restriction map of `monoIn`; (M) `f_{t,d}` and its reduction). Replaces A's field `fib`, category E/O (`FIbRelD.fib_of monoIn`). |
| `cH43` | data |  | labelling of the `21` rational cusps of `X_H` at the key of `43` (`d = 16`) (track G) |
| `ident43cS` | E/O, M, F |  | (E/O)+(M), with (F) data: track G's identification at the rational cusps of `X_H` at `43` without the (M) field `push_rat` (`Comp.Ident43cS`), and (M) the narrower link `PushRatLink0` (Δ(43) transitive on the 𝔽₂-rational cusps, `π_*` at rational cusps, the labelling `c_j = π(⟨r⟩^j c₀)`), from which `push_rat` is proved (`Comp.Ident43cS.toH0`, track M) |
| `pr43c` | structure |  | `Paper57.Stage4.Comp.PushRatLink0 FD 43 16 21 3 cH43` |
| `cH97` | data |  | labellings of the rational cusps of `X_H` at the keys of `97` (`d = 20`), `67`, `61` (`d = 21`) and `37` (`d = 11`) (track C) |
| `cH67` | data |  | `Fin 11 → FD.Pt 67 21` |
| `cH61` | data |  | `Fin 15 → FD.Pt 61 21` |
| `cH37` | data |  | `Fin 18 → FD.Pt 37 11` |
| `ident97S` | E/O, M, F |  | (E/O)+(M), with (F) data: track C's identifications at the rational cusps of `X_H` at `97`, `67`, `61` and `37` without the (M) field `push_rat` (`Comp.Ident97S`, …), and (M) the narrower links `PushRatLinkG` at `97`, `67`, `61` (one generator `⟨r^n⟩` of `H`) and `PushRatLink0` at `37`, from which `push_rat` is proved (`Comp.Ident97S.toHG`, …, track M) |
| `pr97` | structure |  | `Paper57.Stage4.Comp.PushRatLinkG FD 97 20 8 5 cH97` |
| `ident67S` | structure |  | `Paper57.Stage4.Comp.Ident67S FD cH67` |
| `pr67` | structure |  | `Paper57.Stage4.Comp.PushRatLinkG FD 67 21 11 2 cH67` |
| `ident61S` | structure |  | `Paper57.Stage4.Comp.Ident61S FD cH61` |
| `pr61` | structure |  | `Paper57.Stage4.Comp.PushRatLinkG FD 61 21 15 2 cH61` |
| `ident37cS` | structure |  | `Paper57.Stage4.Comp.Ident37cS FD cH37` |
| `pr37c` | structure |  | `Paper57.Stage4.Comp.PushRatLink0 FD 37 11 18 2 cH37` |
| `ident37` | E/O, M, F | [DKSS, Prop. 5.3] | (E/O)+(M), with (F) data (including the Δ-transport and the criterion of [DKSS, Prop. 5.3]; logically equivalent to the record, review C): the cotangent matrices at the second `O₁₀` at `37`, after the diamond transport, are the explicit matrices of `audit11/decic37_jets.m` (track C, `Cert.Ident37`); with `K37.check37` it gives the record `FI37` (`Cert.fi37_of`), finite evidence in Stage 2 (`audit11/decic37.log` line 5). |
| `ident43` | E/O, M, F | [DKSS, Prop. 5.3] | (E/O)+(M), with (F) data (including the Δ-transport and the criterion of [DKSS, Prop. 5.3]; logically equivalent to the record, review C): the cotangent matrices at `O₁₄` at `43`, after the diamond transport, are the explicit matrices of `degree16/known43_cot_data.m` (track C, `Cert.Ident43`); with `K43.check43` it gives the record `FI43` (`Cert.fi43_of`), finite evidence in Stage 2 (`known43_cusp_patterns = 231`). |
| `cusp61` | data |  | labelling `k ↦ ⟨r⟩^k c₀` of the `30` rational cusps of `X₁(61)` at `key61fi` (track I; `r = 2`, the `DiamondRoot` of `degree22/full61/units_data.m`, in the archive's direction `A·D^k`) |
| `ident61sS` | E/O, M, F |  | (E/O)+(M), with (F) data: track I's identification at the rational cusps of `X₁(61)` at `key61fi` without the (M) field `push_rat` (`Comp.Ident61sS`), and (M) `PushRatLink0`, from which `push_rat` is proved (track M) |
| `pr61s` | structure |  | `Paper57.Stage4.Comp.PushRatLink0 FD 61 key61fi 30 2 cusp61` |

## [`RelD53InputsM`](Paper57/Stage4/Comp/RelDG.lean#L361)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `B` | structure |  | the data |
| `f_mem` | M |  | (M) as `RelD53InputsH.f_mem` |
| `red_f` | M |  | (M) as `RelD53InputsH.red_f` |
| `ffz` | M, E | [`lem:relD`](../paper/sections/02_notation.tex#L170) | (M), (E)+(M) the narrower inputs of the remark after `lem:relD` (`fF_zero_of`) |
| `onL_iff` | M |  | (M) guarded, as `RelD53InputsG.onL_iff` |
| `w_zero` | M |  | (M) as `RelD53InputsH.w_zero` |
| `expand_w` | M |  | (M) guarded, as `RelD53InputsG.expand_w` |
| `mw_red` | M |  | (M) guarded, as `RelD53InputsG.mw_red` |
| `tangent` | M |  | (M) as `RelD53InputsH.tangent` |
| `rank_ker` | M |  | (M) as `RelD53InputsH.rank_ker` |
| `Dd` | structure |  | the data of the descent step |
| `desc` | M |  | (M) as `RelD53InputsH.desc` |
| `onL_pt` | M |  | (M) as `RelD53InputsH.onL_pt` |

## [`KatoBundle4`](Paper57/Stage4/Kato/Keys.lean#L225)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `K` | structure |  | Abstract data: `A_q`, the Hecke algebra and the predicate "kills the `A_f` with `L(f, 1) = 0`" on `Pic(X_H)` at the keys (track J's `KatoData`) |
| `keys` | M, E/O |  | (M), and (E/O) at the three keys with `H` non-trivial: the per-key links (`KatoKeys4`) |
| `cusps` | M, F |  | (M)+(F) the records at the entries of `cuspTable` (as `Stage3.Kato.KatoBundle.cusps`, whose docstring lists the archive computations) |
| `k43` | M, F |  | (M)+(F) the record at `key43` (as `Stage3.Kato.KatoBundle.k43`) |
| `k61` | M, F |  | (M)+(F) the record at `key61fi` (as `Stage3.Kato.KatoBundle.k61`) |

## [`Ident53GH`](Paper57/Stage3/Cert2/IdentGH.lean#L18)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rat` | M |  | (M) `c_k = ⟨g⟩^k c₀` is an `𝔽₂`-rational cusp of `X₁(53)_{𝔽₂}` |
| `inj` | M |  | (M) the `c_k` are distinct |
| `surj` | M |  | (M) and they are all the rational cusps |
| `orb_eq` | M |  | (M) the two orbits of `⟨10⟩` are the even and the odd cusps |
| `ident` | E/O, M, F | [DKSS, Prop. 5.3] | (E/O)+(M), with (F) data: the criterion of `[DKSS, Prop. 5.3]` at key `53` (as `Ident53G.ident`) |

## [`FILink37`](Paper57/Stage3/Kato/Basic.lean#L126)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `e` | data |  | the identification of `Pic(X_H)` with the core's `Pic(X₁(37))` |
| `e_J` | M |  | (M) it maps `J_H(ℚ)` into `J₁(37)(ℚ)` (degree `0` to degree `0`) |
| `j` | data |  | the identification of the target `J_H^ν(ℚ)` of `t` (`ν = 1`) with `J₁(37)(ℚ) ⊆ Pic(X₁(37))` |
| `j_inj` | M |  | (M) the identification of the target is injective |
| `t_eq` | M |  | (M) `t = ⟨2⟩ - 1` on `J_H(ℚ) = J₁(37)(ℚ)` |
| `jF` | data |  | the identification of `J_H^ν(𝔽₂)` with (a subgroup of) the core's `Pic(X₁(37)_{𝔽₂})` |
| `red_eq` | M |  | (M) reduction modulo `2` on the target is the core's reduction of classes `RP.redP` |

## [`FILink53`](Paper57/Stage3/Kato/Basic.lean#L182)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `e` | data |  | the identification of `Pic(X_H)` with the core's `Pic(X₁(53))` |
| `e_J` | M |  | (M) it maps `J_H(ℚ)` into `J₁(53)(ℚ)` (degree `0` to degree `0`) |
| `j` | data |  | a map from the core's `Pic(X₁(53))` to the target `J_H^ν(ℚ) = J₁(53)(ℚ)` of `t` (`ν = 1`) restricting to the identification on `J₁(53)(ℚ)` (e.g. `c ↦ c - deg(c)c₀`); only its values on `A₃(⟨10⟩ - 1)J₁(53)(ℚ)` enter |
| `t_eq` | M |  | (M) `t = (⟨10⟩ - 1)A₃` on `J_H(ℚ) = J₁(53)(ℚ)`, with the core's `A₃ = T₃ - 1 - 3⟨3⟩` (`HeckeOps.AqP`); the Hecke operators commute, so `(⟨10⟩ - 1)A₃ = A₃(⟨10⟩ - 1)` |

## [`P37Inputs`](Paper57/Stage2/Rel/P37.lean#L85)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `z37` | data |  | Abstract data: the two non-cuspidal rational points of `X₀(37)` (`i = 0`: `j = -7·11³`, `i = 1`: `j = -7·137³·2083³`; `Table37.j37`). |
| `msd37` | E | [MSD, Section 5] | (E) `[MSD, Section 5]` (Mazur–Swinnerton-Dyer): every non-cuspidal rational point of `X₀(37)` is one of the two points `z37 i`. |
| `fib37` | F, M, E |  | (F) + (M) the fibres (`Table37`, `degree09/P37/logs/rational_isogeny_fibers.log` lines 1–2, from `degree09/P37/rational_isogeny_fibers.m`; cross-checked by the review of A2, `review/stage2-scratch-A2/x0_37_fibres.sage`): every non-cuspidal closed point of `X₁(37)` over `z37 i` has degree `fibDeg37 i` (`6` over `j = -7·11³`, three such points; `18` over `j = -7·137³·2083³`, one point). (M): the closed points over `(E, C)` are the Galois orbits of the `x`-coordinates of the `36` points of order `37` of `C` (`j ≠ 0, 1728`), i.e. the irreducible factors of degree `≤ 18` of the `37`-division polynomial of a model of `E` over `ℚ` (the record `1225h1`, `1225h2`); `Table37` keeps exactly these factors (their degrees sum to `18`). |

## [`CMInputsF`](Paper57/Stage3/Leaves/Bundles.lean#L198)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `moduli` | M, E |  | (M) moduli interpretation: `⟨b⟩ (E, P) = (E, bP)`, so if `⟨b⟩` fixes `y = (E, P)` there is an isomorphism `α : E → E` with `α(P) = bP` |
| `pt_order` | M |  | (M) `P` has order `p` |
| `act_one` | M, E |  | (M) `Aut(E)` acts on `E(ℚ̄)` (`act` is a group action) |
| `act_mul` | M |  | (M) `(αβ)(Q) = α(β(Q))` |
| `act_neg1` | M |  | (M) `-1` acts as `-1` |
| `fix_small` | E | [Silverman, Theorem III.10.1, Theorem III.6.2 a) and Corollary III.6.3] | (E) for an automorphism `β ≠ 1` of `E`, `β - 1` is a non-zero isogeny of degree `\|1 - ζ\|² ≤ 4` (`ζ` a root of unity of order `2`, `3`, `4` or `6`; `[Silverman, Theorem III.10.1, Theorem III.6.2 a) and Corollary III.6.3]`), so every point fixed by `β` is killed by some `n ≤ 4` |
| `galP_pt` | M |  | (M) `E` and `P` are defined over `F = ℚ(x)` (`X₁(p)` is a fine moduli space): `σ(P) = P` |
| `galP_act` | M |  | (M) `σ(α(Q)) = σ(α)(σ(Q))` |
| `autOrd_card` | M, E |  | (M) `autOrd y = #𝒪^× = #Aut(E)` |
| `card_le` | E | [Silverman, Theorem III.10.1] | (E) `#Aut(E) ∈ {2, 4, 6}` in characteristic `0` (`[Silverman, Theorem III.10.1]`) |
| `cmf` | M, E |  | (M), (E) the narrower inputs of `cm_field` (`CMField.CMFieldInputs`) |

## [`GCurve`](Paper57/Stage2/Global/Geom.lean#L50)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Cl` | data |  | closed points |
| `deg` | data |  | the degree `[ℚ(x) : ℚ]` |
| `IsCusp` | data |  | cusps |
| `Pt` | data |  | geometric points |
| `cl` | data |  | the closed point below a geometric point |
| `gal` | data |  | the Galois action on geometric points |

## [`GMap`](Paper57/Stage2/Global/Geom.lean#L98)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `f` | data |  | on closed points |
| `fg` | data |  | on geometric points |

## [`FrobPt.Valid`](Paper57/Stage3/Lemmas/FrobPt.lean#L46)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `P_order` | M |  | (M) `P` has order `p` |
| `psiP` | M, E |  | (M) `(E, F(P)) ≅ (E, bP)`, i.e. `εF(P) = bP` |
| `b_lt` | M |  | (M) `b` is reduced modulo `p` |
| `b_mem` | M |  | (M) `b ∈ H̃` (the point is defined over `𝔽_q` on `X_H`) |
| `charpoly` | E | [Silverman, Theorem III.6.2 and Corollary III.6.3] | (E) `ψ` has degree `q` and trace `t`, so `ψ² - tψ + q = 0` in `End(E)` (`[Silverman, Theorem III.6.2 and Corollary III.6.3]`), in particular on `E(𝔽̄_q)` |
| `deg_form` | E | [Silverman, Corollary III.6.3, Lemma V.1.2] | (E) the degree is a positive quadratic form on `End(E)`: `deg(m - nψ) = m² - tmn + qn² ≥ 0` (`[Silverman, Corollary III.6.3, Lemma V.1.2]`) |

## [`GCurve.Valid`](Paper57/Stage2/Global/Geom.lean#L77)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `deg_pos` | E, M (from the referencing field) |  | closed points have positive degree |
| `ncard_fibre` | E, M (from the referencing field) |  | a closed point of degree `n` has exactly `n` geometric points |
| `cl_gal` | E, M (from the referencing field) |  | Galois preserves the closed point below a geometric point |
| `trans` | E, M (from the referencing field) |  | Galois acts transitively on the geometric points of a closed point |

## [`GMap.Valid`](Paper57/Stage2/Global/Geom.lean#L110)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `cl_fg` | E, M (from the referencing field) |  | `∀ y, D.cl (m.fg y) = m.f (C.cl y)` |
| `gal_fg` | E, M (from the referencing field) |  | `∀ σ y, m.fg (C.gal σ y) = D.gal σ (m.fg y)` |
| `cusp_of` | E, M (from the referencing field) |  | `∀ x, D.IsCusp (m.f x) → C.IsCusp x` |

## [`WeilPt.Valid`](Paper57/Stage3/Narrow/WeilY89.lean#L81)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `P_ne` | M |  | (M) `P` has order `89` |
| `Q_ne` | M |  | (M) `Q` has order `89` |
| `phiP` | M |  | (M) `C = ⟨P⟩ ⊆ ker φ` |
| `phiT` | M |  | (M) the choice of `T`: `φ(T) = Q` |
| `fin_E` | E | [Silverman, III.6.4 (b)] | (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) |
| `finrank_E` | E | [Silverman, III.6.4 (b)] | (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) |
| `psiP` | M, E |  | (M) `σ(y) = y`: `(σ(E), σ(𝒫)) ≅ (E, 𝒫)` via `ψ`, so `ψ(σ(P)) ∈ 𝒫 = U · P` |
| `psiQ` | M |  | (M) `σ(y^τ) = y^τ`, where `y^τ = (E/C, 𝒬)` with `𝒬 = U · Q` a `U`-orbit of generators of `φ(E[89])` (the moduli interpretation of `w₈₉` and `x^τ = w₈₉ x`, which follows from the hypotheses: `x` is quadratic with `ℚ(x) = K` and maps to a rational point of `X₀(89)/w₈₉`); so `ψ'(σ(Q)) ∈ 𝒬` |
| `chi_phi` | M |  | (M) `ψ̄` is induced by `ψ`: `ψ̄ ∘ σ(φ) = φ ∘ ψ`, so `χ σ ∘ φ = φ ∘ Ψ σ` |
| `chi_aut` | M |  | (M) `ψ̄ ∘ ψ'⁻¹` is an automorphism `α` of the curve `E/C` over `ℚ̄`, so `χ σ = α ∘ Ψ' σ`; `α` acts `ℤ/89`-linearly on `(E/C)[89]` |
| `cm_fix` | E/O | [`lem:CM`](../paper/sections/02_notation.tex#L31) | (E/O) `lem:CM`, applied to the point `(E/C, Q)` of `X₁(89)` above `y^τ`, of degree at most `22 < (89 - 1)/3`: if an automorphism `α` of `E/C` maps `Q` to `cQ`, then `⟨c⟩` fixes `(E/C, Q)`, so `c = ±1` |
| `e_mu` | E | [Silverman, §III.8], [m] | (E) the Weil pairing takes values in `μ₈₉` (`[Silverman, §III.8]`, `e_m : E[m] × E[m] → μ_m`) |
| `e_add_left` | E | [Silverman, III.8.1 (a)] | (E) bilinearity (`[Silverman, III.8.1 (a)]`) |
| `e_add_right` | E | [Silverman, III.8.1 (a)] | (E) bilinearity (`[Silverman, III.8.1 (a)]`) |
| `e_alt` | E | [Silverman, III.8.1 (b)] | (E) alternating (`[Silverman, III.8.1 (b)]`) |
| `e_nondeg` | E | [Silverman, III.8.1 (c)] | (E) non-degenerate (`[Silverman, III.8.1 (c)]`, in the first variable by (b)) |
| `e_gal` | E | [Silverman, III.8.1 (d)], [Silverman, III.8.2] | (E) Galois transport of the Weil pairing, `e_{σE}(σS, σS') = σ(e_E(S, S'))` for `σ` not necessarily fixing the field of definition of `E` (this is the form used; `[Silverman, III.8.1 (d)]` states it for `σ` fixing that field, and the general form follows from the construction), and compatibility with the isomorphism `ψ` (`[Silverman, III.8.2]` for the isogeny `ψ` of degree `1`) |

## [`NewformData`](Paper57/Stage4/Kato/Model.lean#L94)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Orb` | data |  | the Galois orbits of newforms of weight `2` and level `p` |
| `chi` | data |  | the character of (a newform in) the orbit |
| `Lzero` | data |  | `L(f, 1) = 0` |
| `MW` | data |  | `A_f(ℚ)` |
| `proj` | data |  | the projection `J₁(p)(ℚ) → A_f(ℚ)` (on the core's `Pic p`; only classes of degree `0` enter) |

## [`KatoModel`](Paper57/Stage4/Kato/Model.lean#L112)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `orb_finite` | M |  | (M) there are finitely many Galois orbits of newforms of weight `2` and level `p` (`S₂(Γ₁(p))` is finite-dimensional) |
| `kato` | E | [kato, Corollary 14.3 (2)] | (E) Kato `[kato, Corollary 14.3 (2)]` (Astérisque 295 (2004), p. 235: for an abelian variety `A` over `ℚ` which is a quotient of `J₁(N)`, a finite abelian `K/ℚ` and a character `χ` of `Gal(K/ℚ)` with `L(A, χ, 1) ≠ 0`, the `χ`-part of `A(K)` is finite), with `K = ℚ`, `χ = 1`, `A = A_f`: if `L(f, 1) ≠ 0` then `A_f(ℚ)` is finite. This is the only appeal to Kato in Stage 4's finiteness inputs. |
| `decomp` | E, M | [`lem:finite`](../paper/sections/02_notation.tex#L56) | (E)/(M) the isogeny decomposition `J₁(p) ∼ ∏_f A_f` over `ℚ` (proof of `lem:finite`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K): the map `(proj f)_f : J₁(p)(ℚ) → ∏_f A_f(ℚ)` is induced by an isogeny, so its kernel (the `ℚ`-points of a finite group scheme) is finite. `P.J p` is `J₁(p)(ℚ)`, as `X₁(p)` has a rational point. |
| `dia_J` | M |  | (M) `⟨a⟩` (`p ∤ a`) is an automorphism of `X₁(p)` over `ℚ`, so it preserves `J₁(p)(ℚ)` |
| `dia_proj` | E, M | [`lem:finite`](../paper/sections/02_notation.tex#L56) | (E)/(M) `Δ(p)` acts on `A_f` through the character of `f` (proof of `lem:finite`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K), and the projection to `A_f` is Hecke-equivariant: `proj f ∘ α = χ_f(α) · proj f` for `α ∈ ℤ[Δ(p)]`, where `χ_f(α) ∈ K_f ⊆ End⁰(A_f)`; if `χ(α) = 0` for the embedding `chi f` of `χ_f`, then `χ_f(α) = 0` in the field `K_f`, so `proj f ∘ α = 0` on `J₁(p)(ℚ)`. Only for `α` supported on classes prime to `p`. |
| `lzero_char` | M | [DSt, Definition 5.1] | (M, definition) `[DSt, Definition 5.1]`: a non-trivial (even) character `χ` modulo `p` is strange if some newform of weight `2`, level `p` and character `χ` has `L(f, 1) = 0`; so the character of an orbit with `L(f, 1) = 0` is trivial or strange (with the Galois invariance of the vanishing, see `NewformData`). This is the meaning of the core's abstract `IsStrange`. |

## [`ClosedData`](Paper57/Stage3/Lemmas/Closed.lean#L92)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Fn` | data |  | `ℚ(X₁(p))^×` |
| `ord` | data |  | `ord_x f` |
| `pole` | data |  | the polar divisor |
| `fdeg` | data |  | the degree of `f : X₁(p) → ℙ¹` |
| `IsConst` | data |  | `f` is constant |

## [`FnCurve.Link`](Paper57/Stage3/Lemmas/Closed.lean#L50)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ord_const` | M |  | (M) constants have no zeros or poles |
| `pole_count` | M |  | (M) the polar divisor is the negative part of `div f` |
| `fdeg_pole` | E | [Hartshorne, Proposition II.6.9], [Silverman, Proposition II.2.6 a)] | (E) the degree of a non-constant `f : X → ℙ¹` is the degree of its polar divisor (`[Hartshorne, Proposition II.6.9]`, `[Silverman, Proposition II.2.6 a)]`) |
| `gon_le` | M |  | (M, the definition of the gonality) every non-constant `f ∈ F(X)` has degree `≥ gon_F X` |

## [`FrobPt`](Paper57/Stage3/Lemmas/FrobPt.lean#L28)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `EP` | data |  | `E(𝔽̄_q)` |
| `P` | data |  | the point `P` of order `p` |
| `psi` | data |  | `ψ = εF` on `E(𝔽̄_q)` |
| `b` | data |  | `b ∈ H̃` with `ψ(P) = bP` |
| `t` | data |  | the trace of `ψ` |

## [`IntersectionInputs`](Paper57/Stage3/Narrow/Intersection.lean#L74)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `T_mem` | M |  | (M) `T_n e ∈ 𝕋e` |
| `op_int` | E | [DKSS, p. 289], [DKSS, Corollaries 6.4 and 6.6] | (E) `(T₂ - 3)𝕋e ⊆ H₁(X₀(p), ℤ)` (`[DKSS, p. 289]`: `T₂ - 3` sends `e` into `H₁(X₀(p)(ℂ), ℤ)`, and `H₁(X₀(p)(ℂ), ℤ)` is `𝕋`-stable; used as in the proofs of `[DKSS, Corollaries 6.4 and 6.6]`) |
| `rel` | E | [DKSS, p. 290, the display after Definition 6.5] | (E) `(T₂ - 3)T'_n = L_n` for odd `n` and `L_n - L_{n/2}` for even `n` (`[DKSS, p. 290, the display after Definition 6.5]`, from `T₂T_k = T_{2k}` (`k` odd), `T_{2k} + 2T_{k/2}` (`k` even), valid for `p ≠ 2`), applied to `e` |
| `ip_int` | E | [DKSS, p. 289], [DKSS, p. 290] | (E) the intersection pairing on `H₁(X₀(p)(ℂ), ℤ)` is `ℤ`-valued (`[DKSS, p. 289]`), and `{0, a/M} ∈ H₁(X₀(p)(ℂ), ℤ)` for `p ∤ M` (the cusp `a/M` is `Γ₀(p)`-equivalent to `0`, `[DKSS, p. 290]`) |
| `dkss67` | E | [DKSS, Lemma 6.7] | (E) `[DKSS, Lemma 6.7]` (`M ≥ 3` odd, `p > 2mM` prime, `pu ≡ 1 (mod M)`, `1 ≤ n ≤ m`, `a` prime to `M`): `L_n e • {0, a/M} = ε_M(na) - ε_M(nu/a)`; allowed here up to sign, entry by entry (the paper says "up to sign") |
| `wind_of` | M |  | (M) the meaning of `W p m` (`CorBoundInputs.WindIndep`): `T_1e, …, T_me` are linearly independent in `𝕋e/2𝕋e`, i.e. `Σ λ_n T_n e ∈ 2𝕋e` (`λ_n ∈ ℤ`) implies that all `λ_n` are even |

## [`DyadicInputsH`](Paper57/Stage3/Final2/DyadicH.lean#L279)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D₀` | structure | [`prop:dyadic`](../paper/sections/04_global.tex#L53) | the data of `prop:dyadic` (the fields `gval`, `Qval` are not used: they are replaced in `toData`) |
| `oc` | E, M | [`lem:onecusp`](../paper/sections/04_global.tex#L26) | the narrower inputs of `lem:onecusp` ((E), (M)), as `DyadicInputsD.oc` (they do not involve `gval`, `Qval`) |
| `restH` | E, M | [`lem:dyadic`](../paper/sections/04_global.tex#L38), [`prop:dyadic`](../paper/sections/04_global.tex#L53) | the other inputs of `prop:dyadic`, with `lem:dyadic` narrowed ((E), (M)) |

## [`MSPlus`](Paper57/Stage3/Nonstrange/Inputs.lean#L59)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `V` | data |  | The space. |
| `cusp` | data |  | The cuspidal subspace. |
| `hecke` | data |  | The Hecke operators `T_l` (`l` prime). |
| `sym` | data |  | The modular symbol `{0, ∞}`. |
| `NF` | data |  | The newforms of weight `2`, level `p`, character `χ`. |
| `LZero` | data |  | `L(f, 1) = 0`. |
| `proj` | data |  | The projection to the eigenspace of `f`. |

## [`FqRun`](Paper57/Stage3/Nonstrange/Inputs.lean#L92)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `q` | data |  | The auxiliary prime. |
| `N` | data |  | The ambient dimension `dim M`. |
| `k` | data |  | The dimension of the cuspidal subspace. |
| `T` | data |  | The operator, acting on column vectors. |
| `e` | data |  | The starting vector `e'`. |
| `u` | data |  | The functional `u`. |

## [`IntData`](Paper57/Stage3/Final2/NonstrangeH.lean#L172)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `R` | data |  | `R = ℤ[ζ_n]` localized at a prime above `q` (`n ∣ q - 1`, so the residue field is `𝔽_q`) |
| `ρ` | data |  | the residue map, `ρ ∘ χ_R = χ_q` |
| `ι` | data |  | the embedding with `ι ∘ χ_R = χ` |
| `Tm` | data |  | `T₂` on `M_R` (column vectors, in the basis lifting the computation's basis) |
| `Bd` | data |  | the boundary map `M_R → B_R ≃ R²` (boundary symbols of the two cusps) |
| `Tb` | data |  | `T₂` on `B_R` |
| `s` | data |  | `{0, ∞}` in `M_R` |
| `αm` | data |  | `α = (T₂ - 1 - 2χ(2))(T₂ - 2 - χ(2))` (or its `T₃` analogue) on `M_R` |
| `Φ` | data |  | `M_R ⊗_ι ℂ → V` (the Manin presentation over `ℂ`) |
| `T` | data |  | `T₂` on `V` |
| `α` | data |  | `α` on `V` |

## [`IntLink`](Paper57/Stage3/Final2/NonstrangeH.lean#L202)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rho_surj` | M |  | (M) `ρ` is the residue map of `R` onto `𝔽_q` (surjective: `q` splits in `ℚ(ζ_n)` as `n ∣ q - 1`) |
| `iota_inj` | M |  | (M) `ι` is an embedding |
| `magma_T` | M, F | [Me94, §2.3, proof of Theorem 2] | (M)+(F) (what Magma computes; with (ii), see the module docstring) Magma's `ModularSymbols(χ_q, 2, +1)` over `GF(q)` is `M_R ⊗_ρ 𝔽_q` (the same Manin presentation with the relations reduced; `q ∤ 6`), and its `T₂` (Heilbronn-type matrices, `[Me94, §2.3, proof of Theorem 2]`, as implemented in Magma) is the reduction of `Tm` |
| `magma_e` | M |  | (M, what Magma computes) the computation's `e'` is the reduction of `α{0, ∞}` |
| `bd_rank` | M, F |  | (M)+(F) (what Magma computes, with the record's `N = k + 2`; the freeness of the lattice, equivalent to `k = dim S₂(p, χ)`, was checked for all 10991 pairs by review E, `review/stage3-scratch-E/`) the boundary map over `𝔽_q` has rank `2` (the cuspidal subspace of Magma's space has dimension `k = N - 2`) |
| `bd_T` | E/M | [Me94, §2.1, Proposition 11], [Me94, §1.4, Propositions 5, 6] | (E/M) (`[Me94, §2.1, Proposition 11]` and its proof: `∂ ∘ T_Δ = T̃_Δ ∘ ∂`, Stage 3 review of track H) the Hecke operators commute with the boundary map (`T₂` acts on the boundary symbols by `Tb`; the boundary map `[Me94, §1.4, Propositions 5, 6]` is that of homology, with which the Hecke correspondences commute; checked in the local copy that §1.4 defines the boundary map and gives its formula on Manin symbols; a pinpoint for the commutation is UNVERIFIED) |
| `e_cusp` | E/M, M | [DS05, Theorem 4.6.2], [DS05, Proposition 5.2.3] | (E/M) `e' = α{0, ∞}` is cuspidal: `α` kills the boundary symbols, on which `T₂` has the eigenvalues `1 + 2χ(2)`, `2 + χ(2)` of the Eisenstein series of weight `2` and character `χ` (`[DS05, Theorem 4.6.2]`: for `χ` primitive modulo the prime `p` the basis of `E₂(p, χ)` is `E₂^{1,χ}`, `E₂^{χ,1}`; `[DS05, Proposition 5.2.3]`: `T₂ E₂^{ψ,φ} = (ψ(2) + 2φ(2)) E₂^{ψ,φ}`; both checked in the local copy; the identification of the boundary symbols with the Eisenstein part as Hecke modules is (M)); over `R` as `ι` is injective. Also checked by Magma for 5 pairs in review E (Recomputations 3) |
| `hT` | E/M |  | (E/M) `T` (the `T₂` of `V`) is in the Hecke algebra |
| `hα` | E/M |  | (E/M) `α` is in the Hecke algebra |
| `Φ_T` | E | [Me94, §1.7, Proposition 9], [P, (λu, λv)], [P, (u, v)] | (E) base change of the Manin presentation: over `ℂ`, `𝕄₂(Γ) ≅ M/(M^σ + M^τ)` with `M = ℂ[Γ\SL₂(ℤ)]` (`[Me94, §1.7, Proposition 9]` and its proof, with `§1.2, Proposition 1`; `Γ₁(p)`: §2.2; character: §2.5, the quotient identifying `[P, (λu, λv)]` with `χ(λ)[P, (u, v)]`; the star involution: §1.6, Proposition 7, §2.2, Proposition 12; Hecke operators on Manin symbols: §2.3, Theorem 2), all checked in the local copy `Merel - Universal Fourier expansions of modular forms.pdf`; the same presentation over `R` base-changes along `ι` (cokernels commute with `⊗`): `Φ` intertwines `T₂` |
| `Φ_α` | E |  | (E) the same for `α` |
| `Φ_s` | E |  | (E) `Φ` maps the Manin symbol of `{0, ∞}` to `{0, ∞}` |
| `Φ_cusp` | E |  | (E) `Φ` maps the kernel of the boundary map over `ℂ` onto the cuspidal subspace `𝕊₂(p, χ)⁺` (the kernel of the boundary map of `V`) |

## [`Frob2Data`](Paper57/Stage3/Lemmas/Frob2.lean#L30)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Geo` | data |  | the geometric points of `X₁(p)_{𝔽₂}` |
| `cl` | data |  | the closed point below a geometric point |
| `frob` | data |  | the `2`-power Frobenius `Φ` |
| `gdia` | data |  | `⟨a⟩` on geometric points |

## [`Frob2CuspInputs`](Paper57/Stage3/Leaves/CuspFrob.lean#L64)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `sigma2` | data |  | a Frobenius element `σ₂ ∈ Gal(ℚ̄/ℚ)` at the prime `𝔓` of `ℚ̄` above `2` used for the reduction |
| `red` | data |  | reduction modulo `𝔓` of geometric points of `X₁(p)` (to `X₁(p)_{𝔽₂}` over `𝔽̄₂`) |
| `cusp_gal` | E, M |  | (E) Stevens 1985, p. 539, (4.6)–(4.10) with (4.4) (Shimura's canonical model: `τ_r = ⟨r⟩` on the cusps `[a/b]`, `p ∤ b`, the non-rational ones), and Washington, Chapter 2, p. 14 (`σ₂` acts on `ℚ(ζ_p)` as `τ₂`), with (M) the comparison of the paper's moduli interpretation and diamond operators with Shimura's canonical model and Stevens' `⟨r⟩` (up to `⟨r⟩ ↦ ⟨r⟩^{-1}`, Stevens' remark after (4.10); the comparison is the Atkin–Lehner involution `w_p` between the `(E, P)` model of the paper and the canonical model, Stage 3 review of track F, S1): `σ₂` acts on the non-rational cusps of `X₁(p)` as `⟨2⟩` or as `⟨2⟩^{-1}`. The gain over the replaced field is of category (an unreferenced statement modulo `2` becomes a referenced statement in characteristic `0` plus reduction links), not of logical strength (review F, S2). |
| `red_surj` | M |  | (M) every geometric point of `X₁(p)_{𝔽₂}` over a non-rational cusp is the reduction of a geometric point over a non-rational cusp of `X₁(p)` (`FKind.nonRatCusp`: the reductions of the cusps defined over `ℚ(ζ_p)^+`) |
| `red_dia` | M |  | (M) reduction commutes with `⟨2⟩` (`⟨2⟩` extends to the smooth model over `ℤ_{(2)}`), at the non-rational cusps |
| `red_frob` | M |  | (M) reduction maps the Frobenius element `σ₂` (in the decomposition group of `𝔓`) to the `2`-power Frobenius `Φ` of `X₁(p)_{𝔽₂}`, at the non-rational cusps |

## [`PrincipalLink`](Paper57/Stage4/Sieve/Link.lean#L35)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `pt_bij` | M |  | (M) the closed points of `X₁(p)_{𝔽₂}` are the places of its function field (not used by the derivations; part of the meaning of `pt`) |
| `principal_iff` | M |  | (M) `Principal D ↔ ∃ z ∈ K^×, div z = D` (`Stage2/Sieve/Divisors.lean`, `HeckeF2.Principal`) |

## [`SectionRing`](Paper57/Stage4/Sieve/Cert.lean#L181)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `mem` | M |  | (M) `s_i ∈ H⁰(X, 𝓛)` |
| `span` | E, M |  | (E)+(M) the `s_i` span `H⁰(X, 𝓛)` (with `mem`: a basis; dimension count by Riemann–Roch) |
| `indep` | M |  | (M) `p_0, …, p_{N-1}` are linearly independent over `𝔽₂` |
| `mul` | M |  | (M) the multiplication table (computed data) |

## [`RelData`](Paper57/Stage2/Rel/Core.lean#L43)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Y` | structure |  | the quotient `Y = X₁(p)/H'` (closed points, cusps, geometric points, Galois action) |
| `pull` | data |  | `π^* y` for a closed point `y` of `Y` (`π : X₁(p) → Y`): an effective divisor of `X₁(p)` over `ℚ` (of degree `#H' · deg y`; only its support is used) |
| `toX0` | structure |  | the map `Y → X₀(p)` (to C's `X₀(p)`) |
| `RankCond` | data | [`lem:relD`](../paper/sections/02_notation.tex#L170) | **the rank condition** of `lem:relD` for `f = f_{t,d}` (`t` of the key `k`) at `x̄ ∈ X₁(p)^{(d)}(𝔽₂)`, with `L = R + π^*Y^{(r)}` near `x̄`, where `R` is a rational cuspidal divisor with reduction `R̄ ≤ x̄`: `L` is smooth at `x̄` (`H'` acts freely, or tamely, on the support of `x̄ - R̄`) and the kernel of the tangent map of `f_{𝔽₂}` at `x̄` is the tangent space of `L_{𝔽₂}` (for `r = 0`: `f` is a formal immersion at `x̄`) |

## [`RelLinkAt`](Paper57/Stage3/Unify/FIRel.lean#L419)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Y_valid` | structure |  | closed points of `Y` are Galois orbits of geometric points |
| `toX0_valid` | structure |  | `Y → X₀(p)` is a morphism over `ℚ` (cusps pull back to cusps) |
| `pull_cusp` | M (from the referencing field) |  | the points above a cusp of `Y` are cusps of `X₁(p)` |

## [`Ident53H`](Paper57/Stage3/Final2/IdentH.lean#L178)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `rat` | M |  | (M) `c_k = ⟨g⟩^k c₀` is an `𝔽₂`-rational cusp of `X₁(53)_{𝔽₂}` |
| `inj` | M |  | (M) the `c_k` are distinct (`Δ(53)` acts simply transitively on the `26` rational cusps) |
| `surj` | M |  | (M) and they are all the rational cusps |
| `orb_eq` | M |  | (M) the two orbits of `⟨10⟩` are the even and the odd cusps (`⟨10⟩` generates `⟨g²⟩`; `export53.py` asserts `D² ∈ ⟨D^{log 10}⟩`) |
| `ident_orb` | E/O, M | [`lem:relD`](../paper/sections/02_notation.tex#L170) | (E/O)+(M) (the matrix form of the rank condition of `lem:relD`; logically equivalent to the record; Stage 3 review of track C) at `x̄ = orb i + R̄`, `R̄ = ∑ r_k c_k` of degree `8`: the matrix of the cotangent map of `f_{t,21}` (`t = (⟨10⟩ - 1)A₃`) at `x̄` has the columns `R53.vec q`, `q ∈ R53.XSet i r`, and the tangent space of `L = R + π^*Y^{(1)}` at `x̄` is spanned by `R53.fib i 0`; so if these are the only relations (`R53.CotKer`), the rank condition of `lem:relD` holds |
| `ident_ss` | E/O, M |  | (E/O)+(M) (as `ident_orb`) the same at `x̄ = s + R̄` for the supersingular closed point `s = SS₁₃` of degree `13` (`R53.ss53` the columns of `B = coeff(t z, 13)`, the tangent space of `L` spanned by `R53.psi`) |

## [`Quot2Data`](Paper57/Stage3/Unify/FIRel.lean#L639)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `XH` | structure |  | `Y = X₁(p)/⟨2⟩` |
| `piH` | data |  | `X₁(p) → Y` on closed points |
| `piHg` | data |  | `X₁(p) → Y` on geometric points |
| `rhoH` | structure |  | `Y → X₀(p)` (to the `X₀(p)` of `Q`) |

## [`Quot2Link`](Paper57/Stage3/Unify/FIRel.lean#L664)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `XH_valid` | structure |  | closed points of `Y` are Galois orbits of geometric points |
| `rhoH_valid` | structure |  | `Y → X₀(p)` is a morphism over `ℚ` |
| `piH_valid` | structure |  | `X₁(p) → Y` is a morphism over `ℚ` |
| `piH_orbit` | M (from the referencing field) |  | `Y = X₁(p)/⟨2⟩`: two geometric points of `X₁(p)` have the same image on `Y` iff they lie in the same `⟨2⟩`-orbit |

## [`LemYInputsF`](Paper57/Stage3/Final.lean#L98)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `y73F` | E, M | [`lem:Y73`](../paper/sections/06_exceptions.tex#L69), [`lem:finite`](../paper/sections/02_notation.tex#L56) | (E), (M) the inputs of `lem:Y73`, with `lem:finite` for `J_Y` and the Frobenius action on the cusps narrowed (track F, `Leaves.Bundles.Y73InputsF`) |
| `y89F` | E, M | [`lem:Y89`](../paper/sections/06_exceptions.tex#L81) | (E), (M) the inputs of `lem:Y89`, with the Weil step (track D) and `cm_fix` (track F) narrowed |

## [`FIData`](Paper57/Stage2/FI/Core.lean#L41)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Cl` | data |  | closed points of `X_H` over `ℚ` |
| `IsCusp` | data |  | `z` is a cusp of `X_H` |
| `Pt` | data |  | closed points of `(X_H)_{𝔽₂}` |
| `red` | data |  | the specialisation of a closed point of `X_H` (an effective divisor on `(X_H)_{𝔽₂}`) |
| `push` | data |  | `π_* x` for a closed point `x` of `X₁(p)` over `ℚ` (`π : X₁(p) → X_H`): the image `π(x)` with multiplicity `[ℚ(x) : ℚ(π(x))]` |
| `pushF` | data |  | `π_* y` for a closed point `y` of `X₁(p)_{𝔽₂}` |
| `FormalImm` | data |  | `f_{t,d}` (`d = deg x̄`, `t` of the key `k`) is a formal immersion at the effective divisor `x̄ ∈ X_H^{(d)}(𝔽₂)`: the restriction map `∑ t_i^* H⁰(J_{𝔽₂}, Ω¹) → H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)` is surjective |
| `Pic` | data |  | `Pic(X_H)` over `ℚ` |
| `pdeg` | data |  | the degree on `Pic(X_H)` (so `J_H(ℚ)` is its kernel) |
| `Tgt` | data |  | `J_H^ν(ℚ)` (the target of `t`) |
| `t` | data |  | the tuple `t : J_H → J_H^ν` of the key `k` |
| `TgtF` | data |  | `J_H^ν(𝔽₂)` |
| `redT` | data |  | reduction modulo `2` on `J_H^ν(ℚ)` |

## [`FILinkAt`](Paper57/Stage3/Unify/FIRel.lean#L78)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `red_push` | M |  | (M) `red(π_* x) = π_*(x̄)` |
| `push_ne` | M |  | (M) `π_* x ≠ 0` |
| `push_cusp` | M |  | (M) `π` maps cusps to cusps |
| `push_noncusp` | M |  | (M) `π` maps non-cuspidal points to non-cuspidal points |

## [`FIMonoInputs`](Paper57/Stage3/Lemmas/FIMono.lean#L40)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `formalImm_iff` | M | [DKSS, Proposition 5.3] | (M) `FormalImm p k x̄` means that `r_x̄` is surjective (the docstring of `FIData.FormalImm`; `[DKSS, Proposition 5.3]`) |
| `res_surj` | M |  | (M) for `x̄' ≤ x̄`, `H⁰(Ω¹ ⊗ 𝒪_x̄) → H⁰(Ω¹ ⊗ 𝒪_x̄')` is surjective |
| `res_comp` | M |  | (M) restriction is transitive: `r_x̄' = (W_x̄ → W_x̄') ∘ r_x̄` |

## [`FIbInputs`](Paper57/Stage3/Narrow/FIbRelD.lean#L72)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `B` | structure |  | the data |
| `c0_deg` | M |  | (M) `c₀` is a rational cusp: `deg [c₀] = 1` |
| `red_f` | M |  | (M) reduction modulo `2` commutes with `f_{t,d}` (`f_{t,d}` is a morphism over `ℤ_{(2)}` to the Néron model of `J_H^ν`, `D` specialises to `D̄`, `c₀` to `c̄₀`) |
| `fia` | E, M | [`lem:fi`](../paper/sections/02_notation.tex#L144), [DKSS, Lemma 4.2] | (E)+(M) **`lem:fi` a)** (`[DKSS, Lemma 4.2]`, which is already stated in this generality; the (M) part is the identification of DKSS's notion of formal immersion (Definition 4.1) with the surjectivity of the cotangent map, Stage 3 review of track D, should-fix 1), for `W = ℤ₂`, applied to the points of `X_H^{(d)}(ℤ₂)` given by `D₁, D₂ ∈ X_H^{(d)}(ℚ)` (`X_H^{(d)}` is proper over `ℤ_{(2)}`, and `X_H^{(d)}(ℚ) → X_H^{(d)}(ℚ₂)` is injective): if `f_{t,d}` is a formal immersion at `x̄` (the restriction `r_x̄` is surjective), `D₁`, `D₂` reduce to `x̄` and `f(D₁) = f(D₂)`, then `D₁ = D₂` |

## [`Ident43cS`](Paper57/Stage4/Comp/PushRat.lean#L342)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M |  | (E/O)+(M) as `Cert2.Ident43cH.ident` |

## [`PushRatLink0`](Paper57/Stage4/Comp/PushRat.lean#L194)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `img` | data |  | `π : X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points |
| `c0` | data |  | the reduction `c̄₀` of the fixed rational cusp `c₀` |
| `c0_rat` | M |  | (M) as `PushRatLink.c0_rat` |
| `trans` | M |  | (M) as `PushRatLink.trans` |
| `push_pt` | M |  | (M) as `PushRatLink.push_pt` |
| `label` | M |  | (M, definition of the labelling) as `PushRatLink.label` |

## [`Ident97S`](Paper57/Stage4/Comp/PushRat.lean#L299)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M | [DKSS, Prop. 5.3] | (E/O)+(M) as `Final2.IdentH.Ident97H.ident` (the criterion of `[DKSS, Prop. 5.3]`; jets `F97.vec`) |

## [`PushRatLinkG`](Paper57/Stage4/Comp/PushRat.lean#L176)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `img` | data |  | `π : X₁(p)_{𝔽₂} → (X_H)_{𝔽₂}` on closed points |
| `c0` | data |  | the reduction `c̄₀` of the fixed rational cusp `c₀` |
| `c0_rat` | M |  | (M) as `PushRatLink.c0_rat` |
| `trans` | M |  | (M) as `PushRatLink.trans` |
| `push_pt` | M |  | (M) as `PushRatLink.push_pt` |
| `img_gen` | M |  | (M) `π ∘ ⟨r^n⟩ = π` on the `𝔽₂`-rational cusps (`X_H = X₁(p)/H`, `H` generated by the image of `r^n`) |
| `label` | M |  | (M, definition of the labelling) as `PushRatLink.label` |

## [`Ident67S`](Paper57/Stage4/Comp/PushRat.lean#L309)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M |  | (E/O)+(M) as `Final2.IdentH.Ident67H.ident` |

## [`Ident61S`](Paper57/Stage4/Comp/PushRat.lean#L320)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M |  | (E/O)+(M) as `Final2.IdentH.Ident61H.ident` |

## [`Ident37cS`](Paper57/Stage4/Comp/PushRat.lean#L331)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M |  | (E/O)+(M) as `Final2.IdentH.Ident37cH.ident` |

## [`Ident37H`](Paper57/Stage3/Final2/IdentH.lean#L132)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M | [DKSS, Prop. 5.3], [l] | (E/O)+(M) (with the Δ-transport and the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track C) for `y ∈ O10b_37` (`y = ⟨a⟩S̄`, `S̄` the decic point of `audit11/decic37.m`) and a rational cusp `c`, the transport by `⟨a⟩⁻¹` takes `y + c` to `S̄ + c_l`, `c_l` the `l`-th rational cusp of `decic37.m` (`rats`); the matrix of the cotangent map of `f_{t,11}` at `S̄ + c_l` (on the image of `t`, dimension `38`) is `[DecicJets \| CuspJets[l]]` (`K37.vecs l`); if it has rank `11`, `f_{t,11}` is a formal immersion at `y + c` |

## [`Ident43H`](Paper57/Stage3/Final2/IdentH.lean#L155)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M | [DKSS, Prop. 5.3] | (E/O)+(M) (with the Δ-transport and the criterion of `[DKSS, Prop. 5.3]`; logically equivalent to the record; Stage 3 review of track C) for `y ∈ O₁₄` (`y = ⟨a⟩S̄`, `S̄` the source `91` of `degree16/known43_cot.m`) and rational cusps `c, c'`, the transport by `⟨a⟩⁻¹` takes `y + c + c'` to `S̄ + c_j + c_k` (`c_k = D^k c₀`, `j ≤ k`); the matrix of the cotangent map of `f_{t,16}` there is `K43.vecs j k` (the point matrix and the jets of `c_j + c_k`); if it has rank `16`, `f_{t,16}` is a formal immersion at `y + c + c'` |

## [`Ident61sS`](Paper57/Stage4/Comp/PushRat.lean#L353)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ident` | E/O, M |  | (E/O)+(M) as `Cert3.Ident61sH.ident` |

## [`RelDDataH`](Paper57/Stage3/Final2/RelDH.lean#L81)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `f` | data |  | `f = f_{t,21}` on effective divisors of degree `21` over `ℚ`: `D ↦ t[D - 21c₀]` |
| `fF` | data |  | `f_{𝔽₂}` on `X₁(53)^{(21)}(𝔽₂)` |
| `OnL` | data |  | `OnL R x̄ D`: the point of `X₁(53)^{(21)}(ℤ₂)` given by `D` lies on `L = R + π^*Y^{(1)}` (as in `RelDData.OnL`) |
| `v` | data |  | the formal coordinates `v_1, …, v_{20}` at `x̄` cutting out `L` (with `u_1` they form formal coordinates of `X₁(53)^{(21)}_{ℤ₂}` at `x̄`), evaluated at `D` (for `R`, `x̄`), as in `RelDData.v` |
| `ι` | data |  | an index set for formal coordinates of `J₁(53)^ν_{ℤ₂}` at `0` (smooth over `ℤ₂`; `#ι` is the dimension) |
| `w` | data |  | the formal coordinates `w_l` of `J₁(53)^ν_{ℤ₂}` at `0`, on the points of `J₁(53)^ν(ℚ)` reducing to `0` (junk elsewhere) |
| `mw` | data |  | the matrix `(m_{lj})` with `f^*w_l = Σ_j m_{lj} v_j`, evaluated at the point `D` (for `R`, `x̄`) |
| `mwbar` | data |  | the matrix `(m_{lj}(x̄))` over the residue field `𝔽₂` |
| `Tf` | data |  | the tangent map of `f_{𝔽₂}` at `x̄` (for `R`), in coordinates: a tangent vector `ξ` of `X₁(53)^{(21)}_{𝔽₂}` at `x̄` is `(du_1(ξ), (dv_j(ξ))_j) ∈ 𝔽₂ × 𝔽₂^{20}`, and `Tf ξ = (dw_l(T f ξ))_l ∈ 𝔽₂^ι` |

## [`FFZeroInputs`](Paper57/Stage4/Comp/RelDG.lean#L264)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `PicF` | data |  | `Pic(X₁(53)_{𝔽₂})` |
| `clsF` | data |  | the class of a closed point of `X₁(53)_{𝔽₂}` |
| `tF` | data |  | `t = (⟨10⟩ - 1)A₃ : J₁(53)_{𝔽₂} → J^ν_{𝔽₂}` (the `t` of `FD` at `key53`), extended to `Pic` by `t(c̄₀) = 0` |
| `A3F` | data |  | `A₃` on `Pic(X₁(53)_{𝔽₂})` |
| `dia10F` | data |  | `⟨10⟩` on `Pic(X₁(53)_{𝔽₂})` |
| `YF` | data |  | the closed points of degree `1` of `Y_{𝔽₂}` (`Y = X₁(53)/⟨10⟩`), i.e. `Y(𝔽₂)` |
| `pullF` | data |  | `π^*y` on `X₁(53)_{𝔽₂}` |
| `c0` | data |  | the reduction `c̄₀` of the base cusp |
| `c0_lift` | M |  | (M) `c̄₀` is the reduction of a rational cusp `c₀` |
| `rank_onL` | M |  | (M) the presupposition of the rank condition (meaning of `RD.RankCond`, as for `rank_ker`): `x̄` has degree `21` and lies on `L_k = R̄ + π^*Y_k^{(1)}`, i.e. `x̄ = R̄ + π^*y` for a point `y ∈ Y(𝔽₂)` |
| `fF_def` | M |  | (M) `f_{𝔽₂}(Z) = t[Z - 21c̄₀]` for `Z` effective of degree `21` (definition of `f_{t,21}`, `02_notation.tex:139`) |
| `t_ker` | M |  | (M) `t = ι ∘ A₃ ∘ (⟨10⟩ - 1)` (`t = (⟨10⟩ - 1)A₃`), so `t` kills the classes `c` with `A₃(⟨10⟩c - c) = 0` |
| `dia_cls` | M |  | (M) `⟨10⟩` on classes is induced by `⟨10⟩` on closed points |
| `pull_inv` | M |  | (M) `π^*y` is `⟨10⟩`-invariant (`π ∘ ⟨10⟩ = π`) |
| `A3_cusp` | E, M | [`lem:torsion`](../paper/sections/02_notation.tex#L64) | (E)+(M) `lem:torsion` c) (`02_notation.tex:68`: `A_q c = 0` for every rational cusp `c`, as divisors), reduced modulo `2`: `A₃` kills the class of the reduction of a rational cusp |

## [`DescData`](Paper57/Stage3/Final2/RelDH.lean#L150)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `X2` | data |  | closed points of `X₁(53)_{ℚ₂}` |
| `Y2` | data |  | closed points of `Y_{ℚ₂}` |
| `bcX` | data |  | base change of a closed point `x` of `X₁(53)` over `ℚ`: the sum of the closed points of `X₁(53)_{ℚ₂}` above it |
| `bc` | data |  | base change of a closed point `e` of `Y` over `ℚ`: the sum of the closed points of `Y_{ℚ₂}` above it |
| `Over` | data |  | `y` lies over the closed point `e` of `Y` (the image of `y` under `Y_{ℚ₂} → Y` is `e`) |
| `deg2` | data |  | the degree `[ℚ₂(y) : ℚ₂]` |
| `pull2` | data |  | `π^*y` over `ℚ₂` |
| `push2` | data |  | `π_*x` over `ℚ₂` |
| `pushQ` | data |  | `π_*x` over `ℚ` |

## [`DescLink`](Paper57/Stage3/Final2/RelDH.lean#L175)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `over_unique` | M (from the referencing field) |  | a closed point of `Y_{ℚ₂}` lies over at most one closed point of `Y` |
| `bc_nodup` | M (from the referencing field) |  | base change is reduced (characteristic `0`) |
| `mem_bc` | M (from the referencing field) |  | the support of the base change of `e` is the set of closed points over `e` |
| `deg_bc` | M (from the referencing field) |  | base change preserves degrees: `deg e = Σ_{y ∈ e ⊗ ℚ₂} [ℚ₂(y) : ℚ₂]` |
| `bcX_inj` | M (from the referencing field) |  | base change is injective on effective divisors of `X₁(53)` |
| `pull_bc` | M (from the referencing field) |  | base change commutes with `π^*` |
| `push_bc` | M (from the referencing field) |  | base change commutes with `π_*` |
| `push_pull` | M (from the referencing field) |  | `π_*π^* = deg π = 13` (`#⟨10⟩ = 13`) on `Y_{ℚ₂}` |

## [`KatoData`](Paper57/Stage3/Kato/Hecke.lean#L50)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Aq` | data |  | `A_q = T_q - 1 - q⟨q⟩` on `Pic(X_H)` at the key `(p, k)` (the archive computes with the adjoint convention `T_q - q - ⟨q⟩`, inherited from Stage 2; review J) |
| `Hecke` | data |  | the endomorphisms of `J_H` in the Hecke algebra (the ring generated by the `T_n` and the `⟨a⟩`), acting on `Pic(X_H)` at the key `(p, k)` |
| `KillsL0` | data |  | `KillsL0 p k α`: `α` kills the abelian subvariety `A_f ⊆ J_H` for every Galois orbit of newforms `f` of weight `2` and level `p`, with character trivial on `H`, such that `L(f, 1) = 0` |

## [`KatoKeys4`](Paper57/Stage4/Kato/Keys.lean#L119)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `triv` | M |  | (M) the links at the four keys with `H` trivial |
| `h61` | M, E/O |  | (M), (E/O) the link at `(61, 21)`, `#H = 2`, index `15` |
| `h67` | M, E/O |  | (M), (E/O) the link at `(67, 21)`, `#H = 3`, index `11` |
| `h97` | M, E/O |  | (M), (E/O) the link at `(97, 20)`, `#H = 6`, index `8` |

## [`KatoKey`](Paper57/Stage3/Kato/Hecke.lean#L86)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `ι` | data |  | the index set of the tuple `t` |
| `κ` | data |  | the Hecke-polynomial factors `κ_i = κ(T_{n_i})` |
| `q` | data |  | the auxiliary primes `q_i` |
| `emb` | data |  | a map from tuples of classes to the target `J_H^ν(ℚ)` of `t`, restricting to the identification `J_H(ℚ)^ι = J_H^ν(ℚ)` on classes of degree `0` (e.g. subtracting `deg(c)` times a rational cusp in each coordinate); only its values on tuples in `J_H(ℚ)` enter |
| `t_eq` | M |  | (M) `t = (κ_i A_{q_i})_i` on `J_H(ℚ)`; the Hecke algebra is commutative, so `κ_i A_{q_i} = A_{q_i} κ_i` |
| `q_mem` | M |  | (M, the choice of `t` in the archive) `q_i ∈ {3, 5, 7}` |
| `hecke` | M |  | (M) `κ_i` is a polynomial in a Hecke operator `T_n` (possibly times diamond operators), so an endomorphism of `J_H` in the Hecke algebra |
| `kill` | F, E | [DSt, Table 2] | (F), and (F)+(E) at `(61, 21)`, `(67, 21)`, `(97, 20)` (the archive certificate there covers the trivial character, the other characters trivial on `H` being non-strange by `[DSt, Table 2]`; review J recomputed the kill directly on `J_H` in Magma) `κ_i` kills the abelian subvarieties of `J_H` attached to the newforms with `L(f, 1) = 0` (archive computation: see the field of `KatoBundle` at this key) |

## [`CMData`](Paper57/Stage3/Lemmas/FixedCM.lean#L33)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Aut` | E |  | `Aut(E)` |
| `EP` | data |  | `E(ℚ̄)` |
| `pt` | data |  | the point `P` |
| `act` | E |  | the action of `Aut(E)` on `E(ℚ̄)` |
| `neg1` | data |  | the automorphism `-1` |
| `GalF` | data |  | `Gal(ℚ̄/F)`, `F = ℚ(x)` |
| `galA` | data |  | `σ(α) = σ ∘ α ∘ σ⁻¹` |
| `galP` | data |  | `σ` on `E(ℚ̄)` |

## [`CMFieldInputs`](Paper57/Stage3/Leaves/CMField.lean#L50)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `C` | structure |  | the data |
| `gq_surj` | M |  | (M) every `τ ∈ Gal(ℚ̄/ℚ)` fixing `F` comes from track B's `Gal(ℚ̄/F)` |
| `aw_gal` | M |  | (M) `a` is Galois-equivariant: `a_{σ(α)} = σ(a_α)` for `σ ∈ Gal(ℚ̄/F)` (`E` and `ω` are defined over `F`) |
| `cmIn_of` | E, M | [Silverman, Corollary III.5.6 (a), (b)], [Silverman, Corollary III.9.4] | (E) `[Silverman, Corollary III.5.6 (a), (b)]` (`a` is an injective ring homomorphism on `End(E)` in characteristic `0`) and `[Silverman, Corollary III.9.4]` (`End(E) ⊗ ℚ` is `ℚ` or imaginary quadratic), with (M) the definition of `CMIn`: for an automorphism `α ≠ ±1` of `E`, the CM field of `E` is `ℚ(a_α)`; if `a_α ∈ F`, it is contained in `F`, i.e. `CMIn y`. This is essentially the replaced field `cm_field`: only the Galois descent `a_α ∈ F` is proved (Stage 3 review of track F, S3); like the original, it has no `p.Prime → 5 ≤ p` guard (S7) |

## [`IntersectionData`](Paper57/Stage3/Narrow/Intersection.lean#L42)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `V` | data |  | `H₁(X₀(p), ℚ)` |
| `H` | data |  | `H₁(X₀(p), ℤ)` |
| `Te` | data |  | `T_n e` |
| `TE` | data |  | `𝕋e` |
| `op` | data |  | `T₂ - 3` |
| `ip` | data |  | the intersection number with `{0, a/M}` |

## [`DyadicData`](Paper57/Stage3/Lemmas/Dyadic.lean#L41)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Eff` | data |  | effective divisors of degree `k` on `X₀(p)` over `ℚ` with reduction `k∞` modulo `2` |
| `inf` | data |  | `k∞` |
| `dbl` | data |  | `D ↦ 2D` |
| `A` | data |  | `A(ℚ)` for the winding quotient `A = J₀(p)/I J₀(p)` |
| `AF` | data |  | `A(𝔽₂)` (the special fibre of the Néron model) |
| `redA` | data |  | reduction modulo `2` on `A(ℚ)` |
| `fmap` | data |  | `f_k(D) = π[D - k∞]` |
| `ED` | data |  | `E_D(t) = ∏_j (1 - q_j t)`, `q_j` the values of the `q`-parameter at `∞` at the points of `D` |
| `s` | data |  | the formal coordinates `s_i(D)` at `k∞` (the elementary symmetric functions of the `q_j`) |
| `gval` | data | [`lem:dyadic`](../paper/sections/04_global.tex#L38) | `g_i(f_k(D))`, `g_i` the formal functions of `lem:dyadic` on `A_{ℤ₂}` at `0` |
| `Qval` | data | [`lem:dyadic`](../paper/sections/04_global.tex#L38) | `Q_i(s(D))`, `Q_i ∈ (s_1, …, s_k)²` as in `lem:dyadic` |

## [`OnecuspInputs`](Paper57/Stage3/Lemmas/Onecusp.lean#L125)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `O` | structure |  | the data |
| `toEff` | M |  | (M) data: if `E` has multiplicative reduction at every prime `v ∣ 2` met by the points of `D₀`, with `P` in the identity component of the Néron model at all of them (`b`) or at none of them (not `b`), so that all the points of `D₀` reduce to the cusp `∞` (if `b`), resp. `0` (if not `b`), then `D₀` (if `b`), resp. `w_p D₀` (if not `b`; `w_p` swaps the two cusps and commutes with reduction), is an effective divisor of degree `d` over `ℚ` reducing to `d∞`, i.e. an element of `Eff p d`. (Stage 3 review of track B, must-fix M1: the hypothesis was "`cuspInf` is constant", which for `b = false` also covers good reduction, where neither divisor reduces to `d∞`.) |
| `toEff_ne` | M, E |  | (M) `D₀` and `w_p D₀` have no cusps in their support (`(E, ⟨P⟩)` is a non-cuspidal point), so `2D₀ ≠ 2d∞` |
| `fv_pos` | M |  | (M) residue degrees and ramification indices are positive |
| `ev_pos` | E, M (from the referencing field) |  | `∀ {d p : ℕ} {w : PointOfOrder d p} (v : O.Plc w), 1 ≤ O.ev v` |
| `sum_ef` | E | [Neukirch, Proposition I.8.2] | (E) `∑_{v ∣ 2} e_v f_v = [K : ℚ] = d` (`[Neukirch, Proposition I.8.2]`) |
| `good` | E | [Silverman, Proposition VII.3.1 b)] | (E) good reduction at `v`: `P` reduces to a point of order `p` of the reduced curve over the residue field `𝔽_{2^{f_v}}` (reduction is injective on the prime-to-`2` torsion, `[Silverman, Proposition VII.3.1 b)]`) |
| `additive` | E | [Silverman, Propositions VII.2.1 and VII.2.2], [Silverman, Theorem VII.6.1] | (E) additive reduction at `v`: `E₀(K_v)/E₁(K_v) ≅ Ẽ_ns(𝔽_{2^f}) = 𝔽_{2^f}^+` and `E₁(K_v)` are `2`-groups (`[Silverman, Propositions VII.2.1 and VII.2.2]`), so the prime-to-`2` torsion of `E(K_v)` injects into `E(K_v)/E₀(K_v)`, which has order at most `4` (`[Silverman, Theorem VII.6.1]`, Kodaira–Néron); hence `p ≤ 4` |
| `multId` | E | [Silverman, Propositions VII.2.1 and VII.2.2] | (E) multiplicative reduction with `P` in the identity component: `E₀(K_v)/E₁(K_v) ≅ Ẽ_ns(𝔽_{2^f})`, which is `𝔽_{2^f}^×` (split) or of order `2^f + 1` (non-split), and `E₁(K_v)` is a pro-`2` group (`[Silverman, Propositions VII.2.1 and VII.2.2]`), so `p ∣ 2^f - 1` or `p ∣ 2^f + 1` |

## [`DyadicRestH`](Paper57/Stage3/Final2/DyadicH.lean#L242)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `C` | structure | [`lem:dyadic`](../paper/sections/04_global.tex#L38) | the data of `lem:dyadic` |
| `A_finite` | E |  | (E) as `DyadicRest.A_finite` |
| `ker_two` | E |  | (E) as `DyadicRest.ker_two` |
| `red_f` | M |  | (M) as `DyadicRest.red_f` |
| `f_dbl` | M |  | (M) as `DyadicRest.f_dbl` |
| `ED_mod2` | M |  | (M) as `DyadicRest.ED_mod2` |
| `ED_dbl` | M |  | (M) as `DyadicRest.ED_dbl` |
| `s_coeff` | M |  | (M) as `DyadicRest.s_coeff` |
| `s_ne` | M |  | (M) as `DyadicRest.s_ne` |
| `lem` | E, M | [`lem:dyadic`](../paper/sections/04_global.tex#L38) | (E), (M) the narrower inputs of `lem:dyadic` |

## [`Y73InputsF`](Paper57/Stage3/Leaves/Bundles.lean#L34)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data |
| `s_cl` | M |  | (M) `s` on geometric points lies over `s` on closed points |
| `s_piH` | M |  | (M) `s` is induced by `⟨3⟩`: `s ∘ π = π ∘ ⟨3⟩` on geometric points (`π : X₁(73) → Y`) |
| `piHg_surj` | M |  | (M) `π : X₁(73) → Y` is surjective on geometric points |
| `rho_pi` | M |  | (M) `Y → X₀(73)` composed with `π` is `X₁(73) → X₀(73)` |
| `piH_cusp` | M |  | (M) `π` maps cusps to cusps |
| `s_cusp` | M |  | (M) `s` maps cusps to cusps |
| `s_deg` | M |  | (M) `s` preserves degrees |
| `s_inv` | M |  | (M) `s` is an involution (`⟨3⟩² = ⟨9⟩ ∈ ⟨2⟩`, `orders_check`) |
| `pdeg_cls` | M |  | (M) the class of a closed point has degree its degree |
| `cls_s` | M |  | (M) `s` on classes is induced by `s` on points |
| `red_inj` | E | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [katz, Appendix] | (E) `lem:torsion` a) for `ℓ = 3` (`[katz, Appendix]`; `Y` has good reduction at `3`): reduction modulo `3` is injective on `J_Y(ℚ)_tors` |
| `fn_link` | M, E | [`lem:closed`](../paper/sections/02_notation.tex#L96) | (M), (E) the function field facts of `lem:closed` on `Y` (see `Closed.FnCurve.Link`: constants have no zeros or poles, the polar divisor, `deg f = deg (div f)_∞` (E), and `gon = gon_ℚ Y` is the minimal degree of a non-constant function); `lem:closed` itself is proved (`Closed.closed_abs`) |
| `lin_equiv` | M |  | (M) equal classes of effective divisors over `ℚ` are linearly equivalent over `ℚ` (`Y` has a rational point, a rational cusp) |
| `gon_bound` | E | [`prop:gonality`](../paper/sections/02_notation.tex#L80), [NajmanBounds, Theorem 1.2] | (E) `prop:gonality` a) (`[NajmanBounds, Theorem 1.2]`, a bound for `gon_ℂ`, and `gon_ℚ ≥ gon_ℂ`): `gon_ℚ Y ≥ (73² - 1)/(120 · 9)` |
| `mazur73` | E | [mazur78, Theorem 1] | (E) Mazur `[mazur78, Theorem 1]`: `X₀(73)` has no non-cuspidal rational point |
| `deg3_pos` | M |  | (M) closed points of `Y_{𝔽₃}` have positive degree |
| `red_deg` | M |  | (M) reduction preserves degree |
| `red_s` | M |  | (M) reduction commutes with `s` (`s` extends to the smooth model over `ℤ_{(3)}`) |
| `redP_cls` | M |  | (M) the reduction of the class of `y` is the class of its reduction |
| `lift_rat` | M |  | (M) every `𝔽₃`-rational cusp of `Y_{𝔽₃}` is the reduction of a rational cusp of `Y` |
| `cl3_surj` | M |  | (M) every closed point of `Y_{𝔽₃}` has a geometric point |
| `cl3_frob` | M |  | (M) `Φ` preserves the closed point below a geometric point |
| `frob_deg` | M |  | (M) a geometric point of a closed point of degree `j` is defined over `𝔽_{3^j}` |
| `s3_cl` | M |  | (M) `s` on geometric points of `Y_{𝔽₃}` lies over `s` on closed points |
| `fd_valid` | M, E | [`lem:subcover`](../paper/sections/04_global.tex#L202) | (M) moduli interpretation and (E) the characteristic polynomial and degree form of `ψ`, as in `lem:subcover` (see `FrobPt.Valid`, with `p = 73`, `#H = 9`, so `H̃ = {b : b^{18} ≡ 1 (mod 73)}`, the preimage of `⟨2⟩`, `Htilde_check`), for the ordinary closed points of `Y_{𝔽₃}` (the only ones where it is used): an ordinary closed point `z` of degree `j` gives `E/𝔽_q`, `q = 3^j`, with `P` of order `73` and `(E, Φ(P)) ≅ (E, bP)`, `b ∈ H̃`, i.e. `ψ(P) = bP` for `ψ = εΦ` of degree `q` and trace `t` |
| `ord_tr` | E | [Silverman, Theorem III.10.1, Example V.4.5], [Silverman, Exercise 5.10 a)] | (E) for an ordinary `E/𝔽_q` in characteristic `3`: `Aut(E) = {±1}` (`j(E) ≠ 0 = 1728`, as `j = 0 = 1728` is supersingular in characteristic `3`; `[Silverman, Theorem III.10.1, Example V.4.5]`), so `ψ = ±Φ`, and the trace of Frobenius of an ordinary curve is prime to `3` (`[Silverman, Exercise 5.10 a)]`): `3 ∤ t` |
| `ss_frob` | E, M | [NajmanBounds, Lemma 3.2] | (E) `[NajmanBounds, Lemma 3.2]`: `Φ² = ⟨3⟩` on the supersingular points of `X₁(73)` modulo `3`, hence (M) `Φ² = s` on the supersingular geometric points of `Y_{𝔽₃}` |
| `fin` | M, E |  | (M), (E) the narrower inputs of `finite` (`FiniteY73.Y73FiniteLink`) |
| `cusp` | E, M |  | (E), (M) the narrower inputs of `cusp_frob` (`CuspFrob.Y73CuspInputs`) |

## [`Y89GInputsF`](Paper57/Stage3/Final.lean#L75)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `DG` | structure |  | the data |
| `res_fd` | M |  | (M) as `Y89GInputs.res_fd` |
| `res_deg` | M |  | (M) as `Y89GInputs.res_deg` |
| `mazur89` | E |  | (E) as `Y89GInputs.mazur89` |
| `nv` | E |  | (E) as `Y89GInputs.nv` |
| `weilF` | E, M | [`lem:CM`](../paper/sections/02_notation.tex#L31) | (E), (M) the narrower inputs of the Weil-pairing step, with `cm_fix` derived from the core's `lem:CM` (track F, `Leaves.Bundles.WeilInputsF`) |

## [`FIMonoData`](Paper57/Stage3/Lemmas/FIMono.lean#L29)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `V` | data |  | `V = ∑ t_i^* H⁰(J_{𝔽₂}, Ω¹)` for the key `k` at `p` |
| `W` | data |  | `W_x̄ = H⁰(X_{𝔽₂}, Ω¹ ⊗ 𝒪_x̄)` on `(X_H)_{𝔽₂}` |
| `r` | data |  | the restriction `r_x̄ : V → W_x̄` |
| `res` | untagged |  | the restriction `W_x̄ → W_x̄'` for `x̄' ≤ x̄` |

## [`FIbData`](Paper57/Stage3/Narrow/FIbRelD.lean#L51)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `cls` | data | [D] | `D ↦ [D] ∈ Pic(X_H)` |
| `c0` | data |  | the class of the base cusp `c₀` |
| `fF` | data |  | `x̄ ↦ f_{t,d}(x̄) = t[x̄ - d c̄₀] ∈ J_H^ν(𝔽₂)` (`d = deg x̄`) |

## [`TrivKeyLink`](Paper57/Stage4/Kato/Keys.lean#L70)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `e` | data |  | the identification of `Pic(X_H)` (A4's `FD.Pic p k`) with the core's `Pic(X₁(p))` |
| `e_inj` | M |  | (M) the identification is injective (`X_H = X₁(p)` as `H` is trivial) |
| `e_J` | M |  | (M) it maps `J_H(ℚ)` into `J₁(p)(ℚ)` (degree `0` to degree `0`) |
| `e_Aq` | M |  | (M) `A_q = T_q - 1 - q⟨q⟩` of track J's data is the core's `A_q` (`HeckeOps.AqP`), on `J_H(ℚ)`, for `q ∈ {3, 5, 7}` |
| `hecke_J` | M |  | (M) the elements of track J's Hecke algebra (`KatoData.Hecke`, endomorphisms of `J_H`) preserve `J_H(ℚ)` |
| `kill` | E, M |  | (E)/(M, the meaning of `KatoData.KillsL0`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) an `α` in the Hecke algebra which kills the abelian subvarieties `A_f ⊆ J_H` with `L(f, 1) = 0` satisfies `proj f ∘ α = 0` on `J_H(ℚ)` for these `f` (`α` commutes with the projections and acts on `A_f` by `0`) |

## [`HKeyLink`](Paper57/Stage4/Kato/Keys.lean#L92)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `pb` | data |  | the pull-back `π^* : Pic(X_H) → Pic(X₁(p))` along `π : X₁(p) → X_H` |
| `decomp` | E, M | [`lem:finite`](../paper/sections/02_notation.tex#L56) | (E)/(M) (classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) the isogeny decomposition of `J_H` (proof of `lem:finite`): `J_H ∼ ∏ A_f` over the orbits whose character is trivial on `H` (`orderOf χ ∣ idx`), the map being `proj f ∘ π^*` (`π^*` has finite kernel, `π_*π^* = #H`, its image is isogenous to the product of the `A_f` with character trivial on `H`, and `proj f ∘ π^* = 0` for the other `f`); so its kernel on `J_H(ℚ)` is finite |
| `hecke_J` | M |  | (M) the elements of track J's Hecke algebra (`KatoData.Hecke`, endomorphisms of `J_H`) preserve `J_H(ℚ)` |
| `kill` | E, M |  | (E)/(M, the meaning of `KatoData.KillsL0`; classical (Shimura's decomposition of `J₁(p)` up to isogeny over `ℚ`, multiplicity one; theorem numbers UNVERIFIED, no local copy); relabelled (E)/(M) after review K) an `α` in the Hecke algebra of `J_H` which kills the abelian subvarieties `A_f ⊆ J_H` (character trivial on `H`) with `L(f, 1) = 0` satisfies `proj f ∘ π^* ∘ α = 0` on `J_H(ℚ)` for these `f` (`π^*` and `proj f` are Hecke-equivariant and `α` acts on `A_f` by `0`) |
| `torsion_b` | E/O | [`lem:torsion`](../paper/sections/02_notation.tex#L64), [katz, Appendix, Lemma] | (E/O) `lem:torsion` b), first sentence, for `J_H` and `q ∈ {3, 5, 7}` (odd primes `≠ p`): `A_q` kills `J_H(ℚ)_tors` (the paper's proof: Eichler–Shimura `T_q = Frob_q + q⟨q⟩Frob_q^{-1}` on `X_H` modulo `q`, and `[katz, Appendix, Lemma]`, Invent. Math. 62 (1981), p. 502, checked by track J in `Katz1980_IM62_LOG_0030.pdf`, pp. 501–502). Track J's `KatoInputs.torsion_b` restricted to this key. |

## [`CMFieldData`](Paper57/Stage3/Leaves/CMField.lean#L40)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `F` | data |  | `F = ℚ(x)` embedded in `ℚ̄` (through the geometric point `y` above `x`) |
| `gq` | data |  | track B's `Gal(ℚ̄/F)` realised in `Gal(ℚ̄/ℚ)` |
| `aw` | E |  | `a : Aut(E) → ℚ̄`, `α^* ω = a_α ω` for an invariant differential `ω` of `E/F` |

## [`OnecuspData`](Paper57/Stage3/Lemmas/Onecusp.lean#L105)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Plc` | data |  | the primes of `K` above `2` |
| `fv` | data |  | the residue degree `f_v` |
| `ev` | data |  | the ramification index `e_v` |
| `rt` | data |  | the reduction type of `E` at `v` |
| `Emb` | E |  | the embeddings `σ : K → ℚ̄` (the points of the trace divisor `D₀` of `(E, ⟨P⟩)` on `X₀(p)`) |
| `plc` | data |  | the prime of `K` below a fixed prime `v̄` of `ℚ̄` above `2`, via `σ` (not assumed surjective, and `Emb w` is not assumed non-empty; neither is needed) |

## [`DyadicLemDataH`](Paper57/Stage3/Final2/DyadicH.lean#L53)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `Mo` | data | [I] | `M = S[I]` |
| `L` | data |  | `L = π^*H⁰(A_{ℤ₂}, Ω¹) ⊆ M` |
| `a` | data |  | the `q`-expansion coefficient `a_n` at `∞` |
| `r` | data |  | the rank of `𝕋/I` |
| `T` | data |  | the coordinates of `T_n` in `𝕋/I ⊗ ℤ₂ ≃ ℤ₂^r` |
| `pc` | data |  | the pairing against the basis, `ω ↦ (a₁(b_k ω))_k` |
| `cot` | data |  | the coefficients of the cotangent map of `f_m` at `m∞` (in the basis `ds_j`) |
| `n` | data |  | `dim A` |
| `dw` | data |  | `π^*` of the invariant differential with value `dw_l(0)` at `0` |
| `wA` | data |  | `w_l` on the points of `A(ℚ)` reducing to `0` |
| `hw` | E |  | `h_{ljk}(s(E))`, the coefficients of the part of `f_m^*w_l` in `(s_1, …, s_m)²`, at `s(E)` |

## [`DyadicLemInputsH`](Paper57/Stage3/Final2/DyadicH.lean#L134)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `wind` | M |  | (M) as `DyadicLemInputs.wind` (the meaning of `W p m` in the coordinates of `C`) |
| `pc_surj` | E | [AU, Lemma 2.1] | (E) as `DyadicLemInputs.pc_surj` (`[AU, Lemma 2.1]`, surjectivity only; pinpoint UNVERIFIED: no local copy, review D) |
| `a_pc` | E |  | (E) as `DyadicLemInputs.a_pc` (`a_n(ω) = a₁(T_n ω)`, `[Diamond–Shurman, Proposition 5.3.1]`, formula (5.13) with `m = 1`; checked by track H in `Diamond, Shurman - A First Course in Modular Forms.pdf`) |
| `raynaud` | E | [AU, Appendix A, Theorem A.1], [ARS, Section 4.4] | (E) as `DyadicLemInputs.raynaud` (`[AU, Appendix A, Theorem A.1]`, `[ARS, Section 4.4]`; pinpoints UNVERIFIED: no local copy, review D): `2M ⊆ L` |
| `parent` | E | [parentformal, Lemma 4.16] | (E) as `DyadicLemInputs.parent` (`[parentformal, Lemma 4.16]`; pinpoint UNVERIFIED: no local copy, review D) |
| `dw_mem` | M |  | (M) `π^*` of the invariant differentials lies in `L = π^*H⁰(A_{ℤ₂}, Ω¹)` |
| `dw_span` | M |  | (M) `L` is spanned by the `dw_l`: the cotangent space of `A_{ℤ₂}` at `0` is free over `ℤ₂` with basis the `dw_l(0)` (`w_l` formal coordinates of the smooth `A_{ℤ₂}` at `0`), it is identified with `H⁰(A_{ℤ₂}, Ω¹)` by the invariant differentials, and `L` is the image of `H⁰(A_{ℤ₂}, Ω¹)` under `π^*` |
| `wA_zero` | M |  | (M) the formal coordinates vanish at `0` |
| `taylor_w` | M, E | [s] | (M) the Taylor expansion of `f_m^*w_l` in the formal coordinates `s_1, …, s_m` at `m∞` (`f_m` is a morphism of formal schemes over `ℤ₂` with `f_m(m∞) = 0`): no constant term, linear part the cotangent map applied to `dw_l(0)` (definition of `cot`), the rest `Σ_{j,k} s_j s_k h_{ljk}` with `h_{ljk} ∈ ℤ₂[[s]]`; evaluated at `s(E)` (in the maximal ideal, so the series converge in `ℤ₂`) |

## [`Y73Data`](Paper57/Stage3/Lemmas/Y73.lean#L120)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `s` | data |  | the involution `s` of `Y` induced by `⟨3⟩`, on closed points |
| `sg` | data |  | `s` on geometric points of `Y` |
| `Pic` | data |  | divisor classes on `Y` over `ℚ` |
| `cls` | data |  | the class of a closed point of `Y` |
| `pdeg` | data |  | the degree of a class |
| `sP` | data |  | `s` on classes |
| `gon` | data |  | `gon_ℚ Y` |
| `Pt3` | data |  | closed points of `Y_{𝔽₃}` (the special fibre of the smooth model over `ℤ_{(3)}`) |
| `deg3` | data |  | their degree over `𝔽₃` |
| `kind3` | data |  | their kind (ordinary, supersingular, `𝔽₃`-rational cusp, other cusp) |
| `s3` | data |  | `s` on closed points of `Y_{𝔽₃}` |
| `red3` | data |  | reduction modulo `3` of a closed point of `Y` (an effective divisor of `Y_{𝔽₃}`) |
| `Pic3` | data |  | divisor classes of `Y_{𝔽₃}` |
| `cls3` | data |  | the class of a closed point of `Y_{𝔽₃}` |
| `redP` | data |  | reduction modulo `3` of classes |
| `Geo3` | data |  | geometric points of `Y_{𝔽₃}` (over `𝔽̄₃`) |
| `cl3` | data |  | the closed point below a geometric point |
| `frob` | data |  | the `3`-power Frobenius `Φ` on geometric points |
| `sg3` | data |  | `s` on geometric points of `Y_{𝔽₃}` |
| `fd` | structure |  | for an ordinary closed point `z` of degree `j`, the moduli data `(E(𝔽̄_q), P, ψ = εΦ, b, t)` over `𝔽_q`, `q = 3^j` (see `FrobPt`, `FrobPt.Valid`); junk elsewhere |
| `Fn` | data | [`lem:closed`](../paper/sections/02_notation.tex#L96) | `ℚ(Y)^×` (for `lem:closed`) |
| `ord` | data |  | `ord_y f` |
| `pole` | data |  | the polar divisor of `f` |
| `fdeg` | data |  | the degree of `f : Y → ℙ¹` |
| `IsConst` | data |  | `f` is constant |

## [`Y73FiniteLink`](Paper57/Stage3/Leaves/FiniteY73.lean#L39)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `pb` | data |  | `π^* : Pic(Y) → Pic(X₁(73))` |
| `pf` | data |  | `π_* : Pic(X₁(73)) → Pic(Y)` |
| `pf_pb` | M | [Silverman, Proposition II.3.6 (e)] | (M) `π_* π^* = [deg π]`, `deg π = #H = 9` (`H = ⟨2⟩` has order `9` in `Δ(73)`, `Y73.orders_check`; `[Silverman, Proposition II.3.6 (e)]`) |
| `pb_J` | M | [Silverman, Proposition II.3.6 (a)] | (M) `π^*` maps classes of degree `0` to classes of degree `0` (it multiplies degrees by `9`; `[Silverman, Proposition II.3.6 (a)]`) |
| `pf_dia` | M |  | (M) `s ∘ π = π ∘ ⟨3⟩`, hence `π_* ∘ ⟨3⟩ = s ∘ π_*` on divisor classes |
| `tors9` | E, M | [`lem:finite`](../paper/sections/02_notation.tex#L56) | (E; a new input, not among the paper's references: this route via `π_*π^* = 9` differs from the paper's proof of `lem:finite`, which uses the isogeny decomposition; Stage 3 review of track F, S6) `J_Y(ℚ̄)[9] ≅ (ℤ/9)^{2g}` is finite (Hindry–Silverman, Theorem A.7.2.7 (ii)), with (M) `Pic⁰(Y) ↪ J_Y(ℚ)`: the classes of degree `0` over `ℚ` killed by `9` form a finite set |

## [`Y73CuspInputs`](Paper57/Stage3/Leaves/CuspFrob.lean#L137)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `sigma3` | data |  | a Frobenius element `σ₃ ∈ Gal(ℚ̄/ℚ)` at the prime `𝔏` of `ℚ̄` above `3` used for the reduction |
| `redY` | data |  | reduction modulo `𝔏` of geometric points of `Y` (to `Y_{𝔽₃}` over `𝔽̄₃`; `Y` is proper with good reduction at `3`) |
| `cusp_gal` | E, M |  | (E) Stevens 1985, p. 539, (4.6)–(4.10) with (4.4), and Washington, Chapter 2, p. 14 (`σ₃` acts on `ℚ(ζ₇₃)` as `τ₃`), with (M) the comparison with Shimura's canonical model as in `Frob2CuspInputs.cusp_gal`: `σ₃` acts on the non-rational cusps of `X₁(73)` as `⟨3⟩` or as `⟨3⟩^{-1}` |
| `red_surj` | M |  | (M) every geometric point of `Y_{𝔽₃}` over a non-rational cusp is the reduction of the image on `Y` of a geometric point over a non-rational cusp of `X₁(73)` |
| `red_frob` | M |  | (M) reduction maps the Frobenius element `σ₃` (in the decomposition group of `𝔏`) to the `3`-power Frobenius `Φ` of `Y_{𝔽₃}` |
| `red_s` | M |  | (M) reduction commutes with `s` (`s` extends to the smooth model over `ℤ_{(3)}`; as `Y73Inputs.red_s` on closed points) |

## [`Y89GData`](Paper57/Stage3/Lemmas/Y89Gal.lean#L91)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `D` | structure |  | the data of `Y89Data` |
| `emb` | data |  | an embedding `ℚ(y) → ℚ̄` |

## [`WeilInputsF`](Paper57/Stage3/Leaves/Bundles.lean#L173)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `W` | structure |  | the data at each `y` |
| `valid` | E, M |  | (E), (M) the facts, see `ValidF` |
| `link` | M |  | (M) the point `(E/C, Q)` of `X₁(89)` at each such `y` (`CMFix.CMFixLink`) |

## [`Y89Data`](Paper57/Stage3/Lemmas/Y89.lean#L128)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `res` | data |  | the residue field `ℚ(y)` of a closed point `y` of `Y` |
| `X0plus` | M |  | `X₀⁺(89) = X₀(89)/w₈₉` (free data: no (M) link ties `X0plus`, `wq` to the quotient by `w₈₉`; they only connect the input `nv` with the hypothesis of `weilGal`, Stage 3 review of track B, should-fix 6) |
| `wq` | data |  | the quotient map `X₀(89) → X₀⁺(89)` on closed points |

## [`WeilPt`](Paper57/Stage3/Narrow/WeilY89.lean#L49)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `E` | data |  | `E[89]` |
| `phi` | data |  | `(E/C)[89]` -/ E' : Type [grpE' : AddCommGroup E'] [modE' : Module (ZMod 89) E'] /-- the isogeny `φ : E → E/C` on `89`-torsion |
| `P` | data |  | `P ∈ 𝒫` |
| `T` | data |  | `T ∈ E[89]` with `φ(T) = Q` |
| `Q` | data |  | `Q ∈ 𝒬` |
| `e` | data |  | the Weil pairing `e₈₉` on `E[89]` |
| `Psi` | E |  | `Ψ σ = ψ ∘ σ`, `ψ : σ(E) → E` the isomorphism with `ψ(σ(𝒫)) = 𝒫` (junk unless `σ` fixes `K`) |
| `chi` | data |  | `Ψ' σ = ψ' ∘ σ`, `ψ' : σ(E/C) → E/C` the isomorphism with `ψ'(σ(𝒬)) = 𝒬` -/ Psi' : (Qbar ≃ₐ[ℚ] Qbar) → E' ≃+ E' /-- `χ σ = ψ̄ ∘ σ`, `ψ̄ : σ(E/C) → E/C` the isomorphism induced by `ψ` |
| `IsAut` | data |  | `α` is the action on `(E/C)[89]` of an automorphism of the curve `E/C` over `ℚ̄` |

## [`ValidF`](Paper57/Stage3/Leaves/Bundles.lean#L129)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `P_ne` | M |  | (M) `P` has order `89` |
| `Q_ne` | M |  | (M) `Q` has order `89` |
| `phiP` | M |  | (M) `C = ⟨P⟩ ⊆ ker φ` |
| `phiT` | M |  | (M) the choice of `T`: `φ(T) = Q` |
| `fin_E` | E | [Silverman, III.6.4 (b)] | (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) |
| `finrank_E` | E | [Silverman, III.6.4 (b)] | (E) `E[89] ≅ (ℤ/89)²` (`[Silverman, III.6.4 (b)]`) |
| `psiP` | M, E |  | (M) `σ(y) = y`: `(σ(E), σ(𝒫)) ≅ (E, 𝒫)` via `ψ`, so `ψ(σ(P)) ∈ 𝒫 = U · P` |
| `psiQ` | M |  | (M) `σ(y^τ) = y^τ`, where `y^τ = (E/C, 𝒬)` with `𝒬 = U · Q` a `U`-orbit of generators of `φ(E[89])` (the moduli interpretation of `w₈₉` and `x^τ = w₈₉ x`, which follows from the hypotheses: `x` is quadratic with `ℚ(x) = K` and maps to a rational point of `X₀(89)/w₈₉`); so `ψ'(σ(Q)) ∈ 𝒬` |
| `chi_phi` | M |  | (M) `ψ̄` is induced by `ψ`: `ψ̄ ∘ σ(φ) = φ ∘ ψ`, so `χ σ ∘ φ = φ ∘ Ψ σ` |
| `chi_aut` | M |  | (M) `ψ̄ ∘ ψ'⁻¹` is an automorphism `α` of the curve `E/C` over `ℚ̄`, so `χ σ = α ∘ Ψ' σ`; `α` acts `ℤ/89`-linearly on `(E/C)[89]` |
| `e_mu` | E | [Silverman, §III.8], [m] | (E) the Weil pairing takes values in `μ₈₉` (`[Silverman, §III.8]`, `e_m : E[m] × E[m] → μ_m`) |
| `e_add_left` | E | [Silverman, III.8.1 (a)] | (E) bilinearity (`[Silverman, III.8.1 (a)]`) |
| `e_add_right` | E | [Silverman, III.8.1 (a)] | (E) bilinearity (`[Silverman, III.8.1 (a)]`) |
| `e_alt` | E | [Silverman, III.8.1 (b)] | (E) alternating (`[Silverman, III.8.1 (b)]`) |
| `e_nondeg` | E | [Silverman, III.8.1 (c)] | (E) non-degenerate (`[Silverman, III.8.1 (c)]`, in the first variable by (b)) |
| `e_gal` | E | [Silverman, III.8.1 (d)], [Silverman, III.8.2] | (E) Galois transport of the Weil pairing, `e_{σE}(σS, σS') = σ(e_E(S, S'))` for `σ` not necessarily fixing the field of definition of `E` (this is the form used; `[Silverman, III.8.1 (d)]` states it for `σ` fixing that field, and the general form follows from the construction), and compatibility with the isomorphism `ψ` (`[Silverman, III.8.2]` for the isogeny `ψ` of degree `1`) |

## [`CMFixLink`](Paper57/Stage3/Leaves/CMFix.lean#L95)

| Field | Tag | Paper or source | Description or field type |
|---|---|---|---|
| `x` | data |  | the geometric point `(E/C, Q)` of `X₁(89)` |
| `nc` | M |  | (M) `(E/C, Q)` is not a cusp (`E/C` is an elliptic curve) |
| `img` | M, E |  | (M) the image of `(E/C, Q)` on `Y = X_H` is `y^τ = (E/C, 𝒬)`, a geometric point above `y` (the conjugate of the geometric point `(E, 𝒫)` of `y` under the non-trivial automorphism `τ` of `K = ℚ(y)`) |
| `aut_dia` | M |  | (M) moduli interpretation of `⟨c⟩ : (E', Q) ↦ (E', cQ)` and of `IsAut`: an automorphism `α` of the curve `E/C` with `α(Q) = cQ`, `c ≠ 0`, is an isomorphism `(E/C, Q) ≅ (E/C, cQ)`, so `⟨c⟩` fixes `x` |

## Prop-valued definitions occurring in the field types above

These entries expand predicates used in the field types.

| Definition | File | Description | Body |
|---|---|---|---|
| `A2KillsTors` | [`Paper57/Stage2/Global/RankZero.lean`](Paper57/Stage2/Global/RankZero.lean) | `A₂` kills `J₁(p)(ℚ)_tors`. | `(p : ℕ) : Prop := ∀ c ∈ P.J p, IsOfFinAddOrder c → P.A2 p c = 0` |
| `CotKer` | [`Paper57/Stage3/Cert/Rel53Basic.lean`](Paper57/Stage3/Cert/Rel53Basic.lean) | **The rank condition** (explicit form): every relation among the cotangent vectors at the positions of `x̄` is `0` or the base relation. | `(c : ℕ) (r : ℕ → ℕ) : Prop := ∀ x : ℕ × ℕ →₀ ZMod 2, ↑x.support ⊆ XSet c r → Finsupp.linearCombination (ZMod 2) v x = 0 → x = 0 ∨ x = base c` |
| `CuspGal` | [`Paper57/Stage3/Leaves/CuspFrob.lean`](Paper57/Stage3/Leaves/CuspFrob.lean) | The Galois action on the non-rational cusps in characteristic `0`: `σ` acts on the geometric points over the non-rational cusps of `X₁(p)` as `⟨a⟩` (first case) or as `⟨a⟩^{-1}` (second case), with one sign for all of them. | `(G : X1Geom X) (p a : ℕ) (σ : G.Γ) : Prop := (∀ x : G.Pt p, NRCusp G x → G.gal σ x = G.gdia a x) ∨ (∀ x : G.Pt p, NRCusp G x → G.gdia a (G.gal σ x) = x)` |
| `DSt22` | [`Paper57/Stage2/Global/RankZero.lean`](Paper57/Stage2/Global/RankZero.lean) | (E) `[DSt, Proposition 2.2]` with `h₁ = x`, `h₂ = 1 + 2⟨2⟩` and `q = 2` (so `t = A₂`), for divisors over `ℚ` (their base change to `ℂ` is compatible with `T₂`, `⟨2⟩` and the cusps, (M)): if `A₂ (D₁ - D₂) = 0` as a divisor, i.e. `T₂D₁ + D₂ + 2⟨2⟩D₂ = T₂D₂ + D₁ + 2⟨2⟩D₁`, then `D₁ - D₂` is supported on the cusps, i.e. `D₁ + C₂ = D₂ + C₁` for effective cuspidal divisors `C₁`, `C₂`. | `{X : X1Model} (P : X1Pic X) : Prop := ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ D₁ D₂ : Multiset (X.Cl p), P.T2D D₁ + D₂ + 2 • D₂.map (X.dia 2) = P.T2D D₂ + D₁ + 2 • D₁.map (X.dia 2) → ∃ C₁ C₂ : Multiset (X.Cl p), (∀ x ∈ C₁, X.IsCusp x) ∧ (∀ x ∈ C₂, X.IsCusp x) ∧ D₁ + C₂ = D₂ + C₁` |
| `FqRun` | [`Paper57/Stage3/Nonstrange/Inputs.lean`](Paper57/Stage3/Nonstrange/Inputs.lean) | What the archive records for the computation `W` for the pair `(p, n)`: `q` is a prime with `n ∣ q - 1` and `q ∤ 6p(p-1)`, `dim M = k + 2` (the boundary map has rank `2`), and the sequence `s_i`, `i < 2k`, has linear complexity `≥ k`, certified either * by the paper's Padé certificate (`10376` pairs: the files `large_orders/p*_n*_sequence.m` and `p*_n*_independent_pade.json` were checked by `degree19/verify_large.py`, `degree20/verify_large.py`, `degree21/verify_large.py`, `degree22/verify_large_simd.py` in the working directory: `C[0] == 1`, `deg C ≤ k`, `deg A < k`, `max(deg C, deg A + 1) == k`, `gcd(C, A) == 1`, `C · seq ≡ A mod x^{2k}`, with `ψ = C`, `φ = A`, and `q` prime, `(q-1) % (p-1) == 0`; these per-pair files are *not* in the archive, which keeps the summaries `degree19..22/large_verified.json` with `q`, `k` and the SHA-256 of each sequence file), or * by a Berlekamp–Massey run returning `L = k` (`615` pairs: the per-pair logs `degree18/large_orders/p*_n*.log`, in the archive, line "dim S = k, linear complexity k (trial 1 ...)", checked by `degree18/verify_large_orders.py`); `LinCompGE` is the output of Magma's `BerlekampMassey` (`degree18/strange_primes.magma`, `krylov_dimension_bound`), whose correctness (the returned `L` is the linear complexity; Massey, IEEE Trans. Inform. Theory 15 (1969), 122–127, Theorem 1 and the algorithm's analysis, pinpoint UNVERIFIED) is part of this record. `scripts/stage3/E/check_records.py` (log `logs/stage3/E/check_records.log`) checks from the archive that each of the `10991` pairs of `largeRows` has such a record (`10376` Padé, `615` Magma), with the recorded `q` prime, `n ∣ q - 1` and `q ∤ 6p(p-1)`, and for the Magma logs linear complexity `= dim S` on trial 1 (operator `T₂`). | `.Record (W : FqRun) (p n : ℕ) : Prop := W.q.Prime ∧ n ∣ W.q - 1 ∧ ¬ W.q ∣ 6 * p * (p - 1) ∧ W.N = W.k + 2 ∧ ((∃ φ ψ : (ZMod W.q)[X], PadeCert W.seq W.k φ ψ) ∨ LinCompGE W.seq (2 * W.k) W.k)` |
| `Frob2` | [`Paper57/Stage3/Unify/Census.lean`](Paper57/Stage3/Unify/Census.lean) | `lem:frob2` (as in `StabInputs.frob2`): `⟨2⟩` fixes every supersingular closed point and every non-rational cusp of `X₁(p)_{𝔽₂}`, for every prime `p ≥ 5`. | `(F : F2Model) : Prop := ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ y : F.Pt p, (F.kind y = FKind.supersingular ∨ F.kind y = FKind.nonRatCusp) → F.dia 2 y = y` |
| `HasseWaterhouse2` | [`Paper57/Stage2/Bound/Admissible.lean`](Paper57/Stage2/Bound/Admissible.lean) | (E) Hasse's bound and the supersingular traces in characteristic `2` (Deuring, Waterhouse Theorem 4.1): for every elliptic curve `E` over `𝔽_{2^f}`, `f ≥ 1`, with `t = 2^f + 1 - #E(𝔽_{2^f})`, we have `t² ≤ 4 · 2^f`, and if `t` is even then `t ∈ ssTraces f` (`0, ±2^{(f+1)/2}` for odd `f`; `0, ±2^{f/2}, ±2^{f/2+1}` for even `f`). | `: Prop := ∀ f : ℕ, 1 ≤ f → ∀ E : WeierstrassCurve (GaloisField 2 f), E.IsElliptic → ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) ^ 2 ≤ 4 * 2 ^ f ∧ (2 ∣ ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) → ((2 : ℤ) ^ f + 1 - (Nat.card E.toAffine.Point : ℤ)) ∈ ssTraces f)` |
| `InOrbit113` | [`Paper57/Stage2/Sieve/Sieve113.lean`](Paper57/Stage2/Sieve/Sieve113.lean) | `y` is in the `Δ(113)`-orbit of source `i`. | `{F : F2Model} (rep : ℕ → F.Pt 113) (i : ℕ) (y : F.Pt 113) : Prop := ∃ a, Nat.Coprime a 113 ∧ y = F.dia a (rep i)` |
| `Indep` | [`Paper57/Stage3/Cert/FI61Basic.lean`](Paper57/Stage3/Cert/FI61Basic.lean) | **The criterion of `lem:fi`** at `∑ m_k c_k`: the jets at its positions are independent. | `(m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) v (XSet m)` |
| `IndepFull` | [`Paper57/Stage3/Cert3/Proj61s.lean`](Paper57/Stage3/Cert3/Proj61s.lean) | **The criterion with the full jets**: the columns of `RelativeCuspJets` at the positions of `∑ m_k c_k` are independent. | `(m : ℕ → ℕ) : Prop := LinearIndepOn (ZMod 2) (fun q => bv (fvec q)) (XSet m)` |
| `IsCensusPt` | [`Paper57/Stage2/Sieve/OrdSieve.lean`](Paper57/Stage2/Sieve/OrdSieve.lean) | `y` is a census point at the level `L`: a `Δ(p)`-translate of a source. | `{F : F2Model} (L : OrdLevel) (rep : ℕ → F.Pt L.p) (y : F.Pt L.p) : Prop := ∃ i, 1 ≤ i ∧ i ≤ L.nSrc ∧ ∃ a, Nat.Coprime a L.p ∧ y = F.dia a (rep i)` |
| `IsCensusPt113` | [`Paper57/Stage2/Sieve/Sieve113.lean`](Paper57/Stage2/Sieve/Sieve113.lean) | `y` is a census point at `113`. | `{F : F2Model} (rep : ℕ → F.Pt 113) (y : F.Pt 113) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 113 ∧ y = F.dia a (rep i)` |
| `IsCensusPt37` | [`Paper57/Stage2/Sieve/Sieve37.lean`](Paper57/Stage2/Sieve/Sieve37.lean) | `y` is a census point at `37`. | `{F : F2Model} (rep : ℕ → F.Pt 37) (y : F.Pt 37) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 37 ∧ y = F.dia a (rep i)` |
| `IsCensusPt41` | [`Paper57/Stage2/Sieve/Sieve41.lean`](Paper57/Stage2/Sieve/Sieve41.lean) | `y` is a census point at `41`. | `{F : F2Model} (rep : ℕ → F.Pt 41) (y : F.Pt 41) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 41 ∧ y = F.dia a (rep i)` |
| `IsCensusPt43` | [`Paper57/Stage2/Sieve/Sieve43.lean`](Paper57/Stage2/Sieve/Sieve43.lean) | `y` is a census point at `43`. | `{F : F2Model} (rep : ℕ → F.Pt 43) (y : F.Pt 43) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 43 ∧ y = F.dia a (rep i)` |
| `IsCensusPt61` | [`Paper57/Stage2/Sieve/Sieve61.lean`](Paper57/Stage2/Sieve/Sieve61.lean) | `y` is a census point at `61`. | `{F : F2Model} (rep : ℕ → F.Pt 61) (y : F.Pt 61) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 61 ∧ y = F.dia a (rep i)` |
| `IsCensusPt97` | [`Paper57/Stage2/Sieve/Sieve97.lean`](Paper57/Stage2/Sieve/Sieve97.lean) | `y` is a census point at `97`. | `{F : F2Model} (rep : ℕ → F.Pt 97) (y : F.Pt 97) : Prop := ∃ i, 1 ≤ i ∧ i ≤ nSrc ∧ ∃ a, Nat.Coprime a 97 ∧ y = F.dia a (rep i)` |
| `IsCensusPtM` | [`Paper57/Stage2/Sieve/MixSieve.lean`](Paper57/Stage2/Sieve/MixSieve.lean) | `y` is a census point at the mixed level `L`: a `Δ(p)`-translate of a source. | `{F : F2Model} (L : MixLevel) (rep : ℕ → F.Pt L.p) (y : F.Pt L.p) : Prop := ∃ i, 1 ≤ i ∧ i ≤ L.nSrc ∧ ∃ a, Nat.Coprime a L.p ∧ y = F.dia a (rep i)` |
| `IsDiamondOrder` | [`Paper57/Local.lean`](Paper57/Local.lean) | `⟨a⟩` has order exactly `k` in `Δ(p) = (ℤ/pℤ)^×/{±1}`: `k` is the least positive integer with `a^k ≡ ±1 (mod p)`. | `(p a k : ℕ) : Prop := 0 < k ∧ (a ^ k % p = 1 ∨ a ^ k % p = p - 1) ∧ ∀ j < k, 0 < j → a ^ j % p ≠ 1 ∧ a ^ j % p ≠ p - 1` |
| `Lift37Src` | [`Paper57/Stage3/Unify/Exc.lean`](Paper57/Stage3/Unify/Exc.lean) | (F) + (M) `prop:37`: the reduction of the closed point of degree `10` of the explicit point of order `37` of Section 3 is the closed point of source `12` (`audit11/stabilizers.log:12`, `AUDIT37_DECIC_WITNESS_MATCH source=12 verified=true`; `audit11/decic_witness.log:1`, from `audit11/verify37_witness.m`; review A4 S2). | `(X : X1Model) (F : F2Model) (R : RedModel X F) (rep37 : ℕ → F.Pt 37) : Prop := ∃ s : X.Cl 37, R.red s = {rep37 12}` |
| `Lift41Src` | [`Paper57/Stage3/Unify/Exc.lean`](Paper57/Stage3/Unify/Exc.lean) | (F) + (M) `prop:41`: the reduction of the closed point of degree `14` of the explicit point of order `41` of Section 3 is the closed point of source `79` (`degree15/known41_lifting.m` line 4 takes source `79`, line 15 asserts that a multiple of the explicit point reduces to its Tate coordinates; log `degree15/known41_lifting.log` line 3, `S15_KNOWN41_DIRECT_TATE_REDUCTION_MATCH_VERIFIED`; `degree15/lift41_charzero.log`, `S15_KNOWN41_CHARACTERISTIC_ZERO_LIFT_VERIFIED`; (M): its reduction is the single closed point `{rep41 79}`). The conjunct `¬ X.IsCusp s` is part of the input here, while `Lift37Src`, `Lift43Src` derive it (review A, should-fix 7); it is true (the script asserts that the discriminant is non-zero) and probably derivable in the same way, which would change the type of this definition and was not done. | `(X : X1Model) (F : F2Model) (R : RedModel X F) (rep41 : ℕ → F.Pt 41) : Prop := ∃ s : X.Cl 41, ¬ X.IsCusp s ∧ R.red s = {rep41 79}` |
| `Lift43Src` | [`Paper57/Stage3/Unify/Exc.lean`](Paper57/Stage3/Unify/Exc.lean) | (F) + (M) `prop:43`: the reduction of the closed point of degree `14` of the explicit point of order `43` (van Hoeij's tables) is the closed point of source `91` (`degree16/lift43_14.m` line 2 takes `AuditSources[91]`; log `degree16/lift43_14.log` line 2, `S16_KNOWN43_DEGREE14_LIFT_MATCH_COMPLETE`). | `(X : X1Model) (F : F2Model) (R : RedModel X F) (rep43 : ℕ → F.Pt 43) : Prop := ∃ s : X.Cl 43, R.red s = {rep43 91}` |
| `MultIdent` | [`Paper57/Stage4/Sieve/Link.lean`](Paper57/Stage4/Sieve/Link.lean) | (M) with (F) data. **Identification of a `lem:mult` certificate** `C` with the divisor `D` of the Stage 2 model: `pt_* D = U - V` with `U, V` effective (the archive's `positive_support` and `negative_support`: the closed points of `D` as families of jets, computed from the 3-isogenies and the diamond action), and the evaluation rows of `C` are the jets of the basis `s` along `U` and `V` (`SrcEval`). | `(pt : F.Pt p → Place (ZMod 2) K) (A : Divisor (ZMod 2) K) (n : ℕ) (s : ℕ → K) (D : F.Div p) (C : SrcCert) : Prop := ∃ U V : Divisor (ZMod 2) K, Finsupp.mapDomain pt D = U - V ∧ 0 ≤ V ∧ SrcEval A n s U V C` |
| `NRCusp` | [`Paper57/Stage3/Leaves/CuspFrob.lean`](Paper57/Stage3/Leaves/CuspFrob.lean) | A geometric point of `X₁(p)` lies over a non-rational cusp: a cusp of degree `> 1` (for `p` prime the cusps have degree `1` or `(p-1)/2`). | `(G : X1Geom X) {p : ℕ} (x : G.Pt p) : Prop := X.IsCusp (G.cl x) ∧ 1 < X.deg (G.cl x)` |
| `PairTask` | [`Paper57/Stage2/Sieve/Sieve53.lean`](Paper57/Stage2/Sieve/Sieve53.lean) | A pair task of total degree `T` (the enumeration of `degreeT/pair_sieve.py`): sources `i ≤ j`, both ordinary, with degrees adding up to `T`, and a relative position `s < 26` of the second point (`s ≤ 13` when `i = j`, as `{x, ⟨2⟩^s x}` and `{x, ⟨2⟩^{26-s} x}` are translates). | `(T i j s : ℕ) : Prop := 1 ≤ i ∧ i ≤ j ∧ j ≤ nSources ∧ i ≠ ssIdx ∧ j ≠ ssIdx ∧ srcDeg blocks i + srcDeg blocks j = T ∧ s < 26 ∧ (i = j → s ≤ 13)` |
| `X0Rat` | [`Paper57/Stage2/Global/Geom.lean`](Paper57/Stage2/Global/Geom.lean) | `X₀(p)` has a non-cuspidal rational point. | `(Q : X1Quot G) (p : ℕ) : Prop := (Q.X0 p).HasNoncuspRational` |
