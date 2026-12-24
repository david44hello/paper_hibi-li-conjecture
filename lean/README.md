<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000244](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000244&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hibi-li-conjecture/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper is named on the [front page of this repository](../README.md).

The numbered results of the paper on the face numbers of the order polytope `O(P)` and the chain polytope `C(P)` of a finite poset `P` are proved here.
No theorem has a result of another work among its hypotheses.

## The compared theorems

Thirty theorems of the namespace `HibiLi.Paper` are compared with [RegistryChallenge.lean](RegistryChallenge.lean), which repeats every definition that they use and imports only Mathlib. In the library they are in [HibiLi/Paper/Statements.lean](HibiLi/Paper/Statements.lean).

| Result of the paper | Theorems in Lean |
| --- | --- |
| Conjecture 1.1 | `conj_1_1_resolved` |
| Theorem 1.2 | `thm_1_2` |
| Theorem 1.2(a) | `fourier_thm_1_1` |
| Example 2.1 | `ex_2_1`, `ex_2_1_facet_counts`, `sec1_X_not_unimod` |
| Theorem 2.2 | `thm_2_2` |
| Proposition 3.1 | `prop_3_1` |
| Lemma 3.2 | `lemma_3_2` |
| Definition 3.3 | `def_3_3_unique_cells` |
| Proposition 3.4 | `prop_3_4` |
| Lemma 3.5 | `lemma_3_5_i_cover`, `lemma_3_5_i_disjoint`, `lemma_3_5_ii`, `lemma_3_5_iii` |
| Lemma 3.6 | `lemma_3_6`, `lemma_3_6_cover` |
| Proposition 3.7 | `prop_3_7` |
| Theorem 4.1, the bound | `thm_4_1`, `thm_4_1_binom` |
| Theorem 4.1, sharpness | `thm_4_1_sharp` |
| Lemma 4.2 | `lemma_4_2` |
| Lemmas 4.3 to 4.6 | `lemma_4_3`, `lemma_4_4`, `lemma_4_5_paper`, `lemma_4_6` |
| Lemma 4.7 | `lemma_4_7` |
| Propositions 5.1 and 5.2 | `prop_5_1`, `prop_5_2` |
| Corollary 5.3 | `cor_5_3` |

Proposition 3.4 is Proposition 5.2 of Fourier's preprint, and it is proved here. The library states 178 theorems. The [table](AUDIT.md) lists them.

## The files

- `HibiLi/Defs/All.lean` has every definition of the 30 statements. `RegistryChallenge.lean` repeats them word for word.
- `HibiLi/Paper/Statements.lean` has the statements. Definitions that only the theorems outside the comparison use are in the other files of `HibiLi/Defs/`, and a few stand beside the proofs.
- `HibiLi/Polytope/` has general facts on polytopes, their faces and subdivisions, `HibiLi/Proofs/` the proofs of the paper, and `HibiLi/Example21/` the face numbers for `X` and for the posets that attain the bound.
- `HibiLi/Proofs/Transversality.lean` has the proof of Proposition 3.4.
- `HibiLi/Proofs/CriterionProof.lean` has the unimodular map of Hibi and Li for posets that do not contain `X`.
- `HibiLi/Proofs/FaceFigure.lean` has the face figures of polytopes.
- `HibiLi/Proofs/EqualEdges.lean` has the proof that `O(P)` and `C(P)` have the same number of edges.
- `HibiLi/Cited/` has two lemmas that the paper cites and the library proves, with their source texts.

The [guide](WHAT_TO_READ.md) explains the definitions. The [notes](AUDIT_NOTES.md) describe how the statements follow the paper.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3.10 or newer and GNU coreutils. In this directory run

```sh
lake exe cache get
./scripts/check.sh
```

The first command downloads the compiled Mathlib. The second one checks the stored hashes, builds the library, asks Lean for the axioms of each theorem, and compares the result with the stored [table](AUDIT.md). The largest file needs about 9 GB of memory. The output ends with

```text
Verified 178 theorems against AUDIT.md using only standard axioms.
```

To compare the library with the 30 statements, run in the same directory

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin`, a checker that comes with Lean, on the `PATH`. `lake comparator` also needs `bubblewrap`. The 30 open proofs in `RegistryChallenge.lean` are deliberate.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
