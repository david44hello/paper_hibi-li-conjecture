# The Hibi–Li (2016) conjecture is fully resolved: Lean proofs

Dave Goel

A finite partially ordered set `P` has two classical polytopes, the order polytope `O(P)` and the chain polytope `C(P)`. Hibi and Li conjectured in 2016 how their numbers of faces compare. This repository contains Lean 4 proofs for the paper *The Hibi–Li (2016) conjecture is fully resolved* ([doi:10.5281/zenodo.23704734](https://doi.org/10.5281/zenodo.23704734), [arXiv:2610.40703](https://arxiv.org/abs/2610.40703)).

## The result

Let `P` have `n` elements, and let `f_k` be the number of faces of dimension `k`. Let `X` be the poset with five elements `a, b < c < g, h`, in which `a, b` are incomparable and `g, h` are incomparable. `P` contains `X` if five of its elements are ordered like this.

1. **The conjecture (`conj_1_1_resolved`, `thm_1_2`).** `C(P)` has at least as many faces of each dimension as `O(P)`. If the numbers agree for one `k` with `2 ≤ k ≤ n-1`, then `O(P)` and `C(P)` are unimodularly equivalent. For edges, `k = 1`, this second part is false, and `X` is a counterexample. The first part is a theorem of Fourier.
2. **The sharp lower bound (`thm_4_1`, `thm_4_1_binom`, `thm_4_1_sharp`).** If `P` contains `X`, then `C(P)` has at least `binom(n-3, k-2)` more faces of dimension `k` than `O(P)`, for every `k` with `2 ≤ k ≤ n-1`. For every `n ≥ 5` one poset attains all these bounds at once.
3. **The equality case (`cor_5_3`).** For `2 ≤ k ≤ n-1` the numbers of faces of dimension `k` agree exactly when `P` does not contain `X`, and exactly when `O(P)` and `C(P)` are unimodularly equivalent.

## Results of other works that are proved here

No theorem has a result of another work among its hypotheses, and no axioms are added. The paper cites these results, and the library proves them.

- **Fourier's Proposition 5.2**, which is Proposition 3.4 of the paper (`prop_3_4`), and his Lemma 4.1, a part of Lemma 3.2. The source is a preprint: G. Fourier, *The Hibi–Li face-number conjecture*, [arXiv:2609.23629v1](https://arxiv.org/abs/2609.23629v1). Theorem 1.2(a) is his Theorem 1.1. It follows from Proposition 3.4 as in the paper (`fourier_thm_1_1`).
- **One half of a theorem of Hibi and Li** (Math. Scand. 118 (2016), Theorem 2.1, in the paper Theorem 2.2). If `P` does not contain `X`, then `O(P)` and `C(P)` are unimodularly equivalent. The proof uses their explicit map (`thm_2_2_no_X`). The other half follows from Theorem 4.1.
- **The number of edges.** `O(P)` and `C(P)` have the same number of edges (T. Hibi, N. Li, Y. Sahara and A. Shikama, Discrete Math. 340 (2017), Theorem 2.1). The proof also shows for both polytopes which pairs of vertices are joined by an edge ([lean/HibiLi/Proofs/EqualEdges.lean](lean/HibiLi/Proofs/EqualEdges.lean)).
- **The face figures of polytopes** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.4 and Chapter 2), used for Lemma 4.7.
- **A lemma of Casabella, Joswig and Kastner** on dual graphs, used for Lemma 3.5.

## The compared theorems

`lake comparator` checks 30 theorems against [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), a file that states them with all their definitions and imports only Mathlib. They are the conjecture, with its second part for `k ≥ 2` and the counterexample for `k = 1`, and all numbered results of the paper. Among them are the face numbers of `O(X)` and `C(X)` (`ex_2_1`) and the posets that attain the bound (`thm_4_1_sharp`, `prop_5_2`). Lemma 3.5 is stated for a switch whose two subdivisions are transverse, and by Proposition 3.4 every switch is of this kind. The rule for the facets of all `O(P)` and `C(P)`, which Example 2.1 cites, is not stated.

The library in `lean/` proves 148 further theorems, on sentences of the paper and on single steps of its proofs. They are not compared. The [table](lean/AUDIT.md) lists all 178.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the 30 statements with all their definitions. It leaves the proofs open.
- [lean/HibiLi.lean](lean/HibiLi.lean) and [lean/comparator.json](lean/comparator.json): the library with the proofs, and the configuration for `lake comparator`. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/README.md](lean/README.md): the library, a guide to its files and definitions, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
