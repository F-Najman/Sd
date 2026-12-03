# Points of prime order on elliptic curves over number fields of degree 9 to 22

Code, ledgers and certificates for the paper

> M. Derickx, F. Najman and M. Stoll, *Points of prime order on elliptic curves over number fields of degree 9 to 22* (2026),

whose LaTeX source is in [`paper/`](paper/). Let `S(d)` be the set of primes `p` such that some elliptic
curve over some number field of degree `d` has a point of order `p`, and `Primes(x)` the set of primes `p <= x`.
The paper proves:

| `d` | `S(d)` |
|---|---|
| 9, 11 | `Primes(31)` |
| 10, 13, 16 | `Primes(37)` |
| 12, 15 | `Primes(37) ∪ {43}` |
| 14, 17, 18, 19 | `Primes(43)` |
| 20 | `Primes(47) ∪ {61}` |
| 21 | `Primes(47)` |
| 22 | `Primes(53) ∪ {67}` |

Together with Mazur, Kamienny, Parent, Derickx–Kamienny–Stein–Stoll and Khawaja this determines `S(d)` for all `d <= 22`.

## Layout

| Folder | Contents | Paper |
|---|---|---|
| `paper/` | LaTeX source (`main.tex`, `sections/`, `refs.bib`) and the compiled `main.pdf` | |
| `occurrences/` | index of the explicit points of order `p` over fields of degree `d` | Prop. 3.3, Table 1 |
| `dyadic/` | an earlier write-up of the general mod-2 version of Oesterlé's bound, now proved in the paper | Cor. 4.6 |
| `large_primes.md` | the admissible primes above `10^5` for each `d` | Cor. 4.7, Prop. 4.13 |
| `audit10/`, `audit11/` | all computations for `d <= 11` (census through degree 11, formal immersion, Hecke obstructions, gonality of `X_1(43)` over `F_2`, the `p = 37` exceptions, large primes for `d = 11`); `audit10` checks the transfer to `d = 10` | Sections 4–6 |
| `degree12/`, …, `degree22/` | the computations for each larger degree; each one reuses the certificates of the smaller degrees after matching the closed points | Sections 4–6 |
| `degree09/` | an independent proof of `S(9) = Primes(31)` (from the nonic classification project), used as a second check | Section 7 |
| `stoll/` | comparison with the list of strange characters modulo all `p < 4·10^5` of M. Stoll (private communication; the list itself is not included) | Section 4.3 |
| `proofs/` | the detailed account of the computations for each degree (`S10_proof_audited.txt`, …, `S22_proof.txt`), the result summaries, the independent audit of `d = 10, 11`, and the note on the correction at `p = 97` | |
| `notes/` | the mathematical review of these proofs made while writing the paper, the CPU time and disk space of the computations, the changes made after the review of 3 November 2026, the check of all the references, the comparison with Stoll's list, and the folders `optimization/` added on 5 November 2026 | |

In each of `audit11/`, `degree12/`, …, `degree22/`:

* `census_sources.m` enumerates the elliptic curves over `F_{2^f}` with a point of order `p` (Section 5.1);
* `full_sieve.py`, `pair_sieve.py`, `mixed_sieve.py` and `stage2*` produce the non-principality certificates of Lemma 5.2,
  and `independent_rank_checks.json` records their independent check in Sage;
* `export_FI*.m`, `check_fi.py`, `check_prefixes.cpp` and `formal_immersion.json` are the formal immersion computations at the rational cusps (Prop. 5.1);
* `relative*.m` and `check_relative*.py` are the relative formal immersion computations (Lemmas 2.12 and 2.13);
* `final_coverage.json` (or `.json.gz`) is the ledger with the reason for every prime up to the bound of Table 2,
  `support_coverage.json` the ledger with the argument for every type of reduction, and `verify_coverage.py` checks them
  (in `degree22` the final check is `verify_final.py`);
* `proof_manifest.json(.gz)` lists the SHA256 hashes of all the proof inputs, including the large files that are not in this repository, and `REPLAY.txt` lists the commands that reproduce the computations.

In `degree20/`, `degree21/` and `degree22/`, the folder `optimization/` contains the programs that the scripts
`run_characters*.py` call for the characters of Lemma 4.12:
* `export_graph_fast.m` exports the Manin symbol relations;
* `prepare_graph.cpp` prepares them, and `prepare_free.py` makes the free plan (`degree21`, `degree22`);
* `verify_graph.py`, `verify_free.py` and `check_graph_prefix.m` check these independently.

It also contains the tests, the benchmarks and the records of their checks (`*_verified.json`). The compiled binaries are
not included; the `g++` commands are in `degree21/REPLAY.txt` and `degree22/REPLAY.txt`. A few large benchmark files listed in `proof_manifest.json.gz` are
only in the Dataverse deposit.

## Which script proves what

| Statement | Files |
|---|---|
| Prop. 2.6 (gonality bounds) | no computation: Theorem 1.2 of F. Najman, *Lower bounds for the gonality and the minimum density degree of modular curves*, <https://hexagonmath.org/2611.01082> |
| Prop. 3.3 (examples) | see [`occurrences/README.md`](occurrences/README.md) |
| Cor. 4.7 (intersection matrices, admissible primes) | `audit11/verify_large_odd_bound.py` (`d = 11`), `degree12/prepare_bound.py` (`d = 12`), `degreeNN/dyadic_jets.json` with `degreeNN/verify_dyadic.py` or `verify_auxiliary.py` (`d >= 13`), `degree22/verify_prime_coverage.py` |
| Lemma 4.11, Prop. 4.12 (characters that are not strange, primes above `10^5`) | `audit11/large_order.m`, `degree12/large_order.m`, `degree12/krylov.cpp`, `degree18/large_order.m`, `degree22/run_characters_simd.py` with `degree22/optimization/`, `degree22/verify_large_simd.py`, `degreeNN/large_selected_orders.json`, `degreeNN/independent_sequence_results.json` |
| Section 4.3, comparison with Stoll's list of strange characters (`10^5 < p < 4·10^5`) | `stoll/check_stoll.py`, `stoll/check_stoll.log`, see [`notes/stoll_crosscheck_2026-11-05.md`](notes/stoll_crosscheck_2026-11-05.md) |
| Prop. 4.13 (primes below `10^5`, Table 3) and the inequalities of Prop. 4.14 and Section 6 | `gonality/verify_medium.py`, `gonality/verify_medium.log` |
| Prop. 5.1, 5.3 | `census_sources.m`, `full_sieve.py`, `pair_sieve.py`, `mixed_sieve.py`, `formal_immersion.json`, `support_coverage.json` in each folder; `degree22/generic113_mixed_sieve.py` |
| Lemma 6.1, Prop. 6.2 (`p = 37`) | `audit11/rational_two.m`, `audit11/stabilizers.m`, `audit11/decic37.m`, `audit11/decic37_jets.m`, `degree09/P37/rational_isogeny_fibers.m` |
| Prop. 6.3 (`p = 41`) | `degree15/lift41_charzero.m`, `degree15/known41_lifting.m`, `degree16/known41_lifting.m` |
| Lemma 6.4, Prop. 6.5 (`p = 43`) | `degree16/torsion43_upper.m`, `degree16/torsion43_Q_first.m`, `degree16/torsion43_reduction.m`, `degree16/two43_h7.m`, `degree13/mixed43_lifting.m`, `degree13/mixed43_tangents.m`, `degree16/lift43_14.m`, `degree16/known43_cot.m` |
| Prop. 6.6 (`p = 53`) | `degree13/two53_verified.json`, `degree17/relative53.m` |
| Lemma 6.7, Prop. 6.8 (`p = 61`) | `degree15/quotient61/verify_sage.py`, `degree15/quotient61/verify_reduction.m`, `degree21/relative61_ss20.m`, `degree21/relative61_o20.m` (that `SS_20` and `O_20` are pullbacks from `X_1(61)/<3>`) |
| Lemma 6.9, Prop. 6.10 (`p = 73`) | `audit11/rational_two.m`, `degree18/quotient_quadratic.m` |
| Prop. 6.11 (`p = 89`) | `degree16/certify_anti89.m`, `degree22/check_quotient89.py`, `degree22/quotient89_cusps.m`, `degree22/argument89.txt` |
| Lemma 6.12, Prop. 6.13 (`p = 97`) | `degree16/certify_anti97.m`, `degree20/strange_eigenvalues.m`, `degree20/sharp97.m` (`d = 20`) |
| Prop. 6.14 (`p = 53, 101, 103`, reductions supported on the rational cusps) | `degree19/full_cusps53.m`, `degree20/full_cusps53.m`, `degree20/strange_eigenvalues.m`, `degree20/sharp101.m` |
| Prop. 6.15, 6.16 (`p = 109, 113`) | `degree22/relative113_nc.m` |

## Rerunning the computations

The computations were run with Magma V2.30-1, SageMath 10.7 (with FLINT, NTL and M4RI), the `mdmagma` package of
Derickx and Sutherland (<https://github.com/nt-lib/mdmagma>, revision `d1c019c`) with Sutherland's models of `X_1(N)`, and `g++`
for the `C++` programs. They were run on the server Mordell from the root of the original workspace
`/home/fnajman/Documents/Codex/2026-10-28/on-this-computer-there-are-a`, whose folder `work/` contains the folders
`degreeNN` and `audit1x` of this repository, and the scripts refer to files as `work/degreeNN/...` (or
`work/audit11/...`). Many scripts also contain absolute paths:

* the path of the workspace itself;
* `/home/fnajman/degree9_torsion/nonic-torsion/mdmagma/` (`mdmagma` and Sutherland's models, a submodule of
  <https://github.com/F-Najman/nonic-torsion>) and a few files in the folder `common/` of that repository;
* `/home/fnajman/webpage_sporadic/` (the data of <https://x1mn-sporadic.github.io>), only in the scripts that search
  for the explicit points of Section 3.

To rerun a script elsewhere, recreate these paths (for example with symbolic links, and with `work/degreeNN -> ../degreeNN`
and `work/audit1x -> ../audit1x` in the workspace folder) or replace them in the script. We do not provide a portable
replay wrapper. The file `REPLAY.txt` in each of the folders `degree16`, …, `degree22` lists the commands in order.

The computations took about 1400 CPU hours in total, between 28 October and 3 November 2026 (see
[`notes/cpu_time.md`](notes/cpu_time.md) for how this was measured).

The complete certificates (about 360 GB, mostly matrices of the non-principality tests, exported modular symbol
spaces and Krylov sequences) are not in this repository. They are deposited at Harvard Dataverse:

> F. Najman, *Computational certificates for prime torsion in degrees 9–22*, Harvard Dataverse, 2026.
> <https://doi.org/10.7910/DVN/5HHEY4>

The files `proof_manifest.json(.gz)` record their SHA256 hashes.

## Notes

The proofs and almost all of the computations were produced with heavy AI assistance (OpenAI and Anthropic
models); see the AI disclosure in the paper. Files in `proofs/` are the original accounts of the computations
for each degree, written during the computations; the paper supersedes them where they differ (for example,
the paper uses Silverberg's bound for points with complex multiplication instead of several Frobenius computations).

The computations were made before the gonality bound `gon_Q X_1(p)/H >= (p^2-1)/(120 #H)` of the gonality paper cited
above was available, with the weaker bounds of Derickx-Stoll (Theorem 3.3) and Booker-Lee-Strömbergsson. The ledgers
`final_coverage.json` and `support_coverage.json` record the arguments of that proof, which does not use the gonality
paper (it is the proof of the first version of the paper). The present version of the paper does not use the
following computations (Section 7 of the paper): the local computations for the pairs `(d,p)` now excluded by
Prop. 4.13, among them all those at `p = 127, 131, 137, 139`, and at `p = 163` for `d = 22` (`degree22/full163/`);
the odd-degree computations `degree19/odd_anti163_character_norms.m`, `degree20/anti167.m`, `degree22/anti173.m`,
`degree21/anti181.m`; `degree16/gonality53_rat.py`, `degree16/gonality53_nonrat.py`; `degree16/census193.m`,
`degree16/quotient193.m`; `degree14/quotient127.m` and the quotient of `X_1(61)` of genus 8 in `degree15/quotient61/`;
the relative formal immersions `degree17/relative61.m`, `degree17/relative73.m`, `degree18/relative73_nc.m`,
`degree21/relative73_multiple.m`, `degree20/relative109.m`, `degree20/relative113_ordinary.m`, `degree17/relative127.m`,
`degree21/quotient127_cusps.m`, `degree21/quotient127_ss.m`, `degree19/stabilizer137_ordinary.m`, the files
`relative103*`, `relative131*`, `relative_cusps*` and `degree19/verify_relative_cusps_intrinsic.py`, and
`degree20/sharp97.m` for `d = 21, 22`.
The changes made after the review of 3 November 2026 are listed in
[`notes/review_response_2026-11-03.md`](notes/review_response_2026-11-03.md), and the check of all the references of
the paper against their sources in [`notes/reference_check_2026-11-03.md`](notes/reference_check_2026-11-03.md).

The code is released under the MIT license (`LICENSE`), except for the files derived from the code of
Derickx–Kamienny–Stein–Stoll, which are under the GPL (see the `DKSS_LICENSE` files).
