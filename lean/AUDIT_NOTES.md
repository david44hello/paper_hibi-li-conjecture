# How the statements follow the paper

The paper is *The Hibi–Li (2016) conjecture is fully resolved*, version 6.10 of November 17, 2026. [HibiLi/Paper/Statements.lean](HibiLi/Paper/Statements.lean) has one theorem for each numbered result and for the sentences and proof steps that make a claim, and the names follow the numbers of the paper. [AUDIT.md](AUDIT.md) lists all of them.

## Results that the paper cites

- **Fourier's Proposition 5.2** is Proposition 3.4 of the paper. The library proves it in `HibiLi/Proofs/Transversality.lean`.
- **The face figures of polytopes** (Ziegler, *Lectures on Polytopes*, Proposition 2.4 and Chapter 2) are proved in `HibiLi/Proofs/FaceFigure.lean`.
- **Theorem 2.1 of Hibi, Li, Sahara and Shikama** on the number of edges is proved (`sec1_edges_agree`, `HibiLi/Proofs/EqualEdges.lean`).
- **Theorem 2.1 of Hibi and Li** is Theorem 2.2 of the paper. The library proves it. If `P` does not contain `X`, it uses their explicit map (`HibiLi/Proofs/CriterionProof.lean`). For the other half see below.
- **Fourier's Lemma 4.1** is the first equality of Lemma 3.2. The library proves it in `HibiLi/Proofs/Fourier41.lean`, along the heuristic that follows Lemma 3.2 in the paper.
- **The lemma of Casabella, Joswig and Kastner** on the dual graph of a subdivision, used for Lemma 3.5(ii), is proved in `HibiLi/Polytope/CJKProof.lean` by a different argument than the one the paper recalls.
- **Stanley's vertex description** of the two polytopes is proved (`sec2_stanley_vertices`).
- **Standard facts on polytopes** from Section 2 are proved where they are used. That a polytope of dimension at least 1 has a facet is derived from the face figures (`sec4_facet_vertex_outside`).
- **The facets of `O(P)` and `C(P)`** (Hibi and Li, Lemma 1.1) are not used. For Example 2.1 the library computes all face numbers of `O(X)` and `C(X)` directly (`ex_2_1`).

## Dependence on Fourier's preprint

The paper says that Theorem 4.1, Corollary 5.3 and Theorem 1.2(b) depend on Fourier's preprint through Lemma 3.2 and Proposition 3.4. The library proves both, so no theorem here depends on the preprint. Part (a) of Theorem 1.2 is Fourier's Theorem 1.1. The library derives it from Proposition 3.4 as the paper does.

## Theorem 2.2

If `P` contains `X`, then by Theorem 4.1 `C(P)` has more faces of dimension 2 than `O(P)`. Unimodularly equivalent polytopes have the same face numbers, so the two polytopes are not equivalent (`sec2_containsX_not_unimod`). Theorem 4.1 does not use Theorem 2.2. For `P = X` the library compares the numbers of facets and needs no hypothesis (`sec1_X_not_unimod`).

## The conventions of Hibi and Li

`sec2_footnote_HL_convention` proves that `v ↦ 1 - v` maps one form of the order polytope onto the other and is a unimodular equivalence. `sec2_HL_chain_convention` proves that maximal chains and all chains give the same chain polytope. `sec2_HL_unimod_convention` proves that the two definitions of unimodular equivalence agree. The headline `conj_1_1_resolved` is derived from the version in the conventions of the paper through these three theorems.

## What is not stated

The library leaves out sentences that report results of other papers without using them, the comparison with earlier work in Table 1 and in the left half of Figure 2, bibliographic remarks, and the outline of the proof. The comment at the beginning of [Statements.lean](HibiLi/Paper/Statements.lean) lists these places.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
