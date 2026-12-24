# The Hibi–Li (2016) conjecture is fully resolved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v7` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/KLFDK.PERHA  
**Preprint (Zenodo, v7):** https://doi.org/10.5281/zenodo.25609238  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.23704734  
**Hexagon Math:** https://hexagonmath.org/2611.00512  
**Expanded version (with further results), v4:** https://hexagonmath.org/2611.00513 · https://mathpreprints.org/JGVPC.ONOUJ · https://doi.org/10.5281/zenodo.25610364

## Abstract

Hibi and Li conjectured that the order polytope 𝒪(P) of a finite poset P has at most as many faces of each dimension as its chain polytope 𝒞(P), and that equality in some dimension k with 1 ≤ k ≤ |P|−1 forces the two polytopes to be unimodularly equivalent. Fourier proved the inequality in a 2026 preprint. Let X be the five-element poset in which an element lies above two incomparable elements and below two other incomparable elements. Using two results from Fourier's preprint, we show that if an n-element poset contains X as an induced subposet, then, for every k with 2 ≤ k ≤ n−1, its chain polytope has at least (n−3 choose k−2) more k-dimensional faces than its order polytope, and that for every n ≥ 5 some n-element poset containing X attains all these bounds at once. Since Hibi and Li showed that 𝒪(P) and 𝒞(P) are unimodularly equivalent exactly when P does not contain X, this proves the equality statement for these values of k. The second version of Fourier's preprint gives an independent proof of this statement. For k = 1, the equality statement is false: the polytopes 𝒪(X) and 𝒞(X) have the same number of edges (Hibi, Li, Sahara and Shikama) but are not unimodularly equivalent. Together with Fourier's inequality, these results settle the conjecture.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hibi-li-conjecture/tree/main/lean . All numbered results of the paper are proved from Mathlib using only Lean's three standard axioms, with no step of this paper and no result of the literature assumed: the answer to Conjecture 1.1 (part (a), part (b) for 2 ≤ i ≤ d − 1, and the counterexample to part (b) for i = 1), Theorems 1.2, 2.2 and 4.1, Propositions 3.1, 3.4, 3.7, 5.1 and 5.2, Lemmas 3.2, 3.5, 3.6 and 4.2 to 4.7, Corollary 5.3, Example 2.1, and that the cells in Definition 3.3 exist and are unique. They are stated as 30 theorems and checked with lake comparator using nanoda 0.4.32. The cited results that the proofs use are proved as well, among them Lemma 4.1 and Proposition 5.2 of Fourier's preprint (arXiv:2609.23629v1), Theorem 2.1 of Hibi and Li (Math. Scand. 118, 2016), the theorem of Hibi, Li, Sahara and Shikama that O(P) and C(P) have the same number of edges (Discrete Math. 340, 2017, Theorem 2.1), the connectivity of dual graphs (Casabella, Joswig and Kastner, Experimental Mathematics 34, 2025, Lemma 2), and the fact on face figures in Ziegler's Lectures on Polytopes (Proposition 2.4 and Chapter 2). Lemma 3.5 is stated for a switch whose two subdivisions are transverse, and by Proposition 3.4 every switch is of this kind. Not formalized: the description of the facets of all O(P) and C(P) that Example 2.1 cites (Lean computes the face numbers of the example directly), and sentences that only report results of other papers, among them the left column of Table 1 and the left half of Figure 2. The files in lean/ name version 6.10 of the paper, whose theorems and numbers are the same.

Theorem numbers as in version 7 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000244&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hibi-li-conjecture/

## Contents

- `paper/Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf`: the paper (v7, 17 pages).
- `paper/Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.tex`: its LaTeX source.
- `paper/fig_before_after.tex`: the figures.
- `paper/expanded/Goel_Hibi_Li_2016_conjecture_fully_resolved_expanded_v4.pdf`: the expanded version (v4, 121 pages), with its LaTeX source `Goel_Hibi_Li_2016_conjecture_fully_resolved_expanded_v4.tex`. Its further results are not formalized in Lean. The programs for its Theorems 9.42 and 9.47 are with version 3.29: https://doi.org/10.5281/zenodo.24487373
- `lean/`: the Lean 4 formalization of the paper (v7).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hibi-li-conjecture/blob/main/timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](https://github.com/david44hello/paper_hibi-li-conjecture/blob/main/timestamps/v7/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:55:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hibi-li-conjecture/blob/main/timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_hibi-li-conjecture/blob/main/timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 18:55:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981467** (`2026-12-24 20:08:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
