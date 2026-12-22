# Reading the statements

Lean checks the proofs. A reader has to check that the definitions and the statements say what the paper says. All of them are in one file, [RegistryChallenge.lean](RegistryChallenge.lean).

## In which order

1. **Polytopes and faces.** `IsPolytope`, `IsFace`, `adim`, `fNum`. A face is a nonempty set of the points at which a linear functional is largest on the polytope. A nonempty polytope is a face of itself, the empty set is not a face. `fNum Q k` is `f_k(Q)`.
2. **The two polytopes.** `orderPolytope`, `chainPolytope`, `UnimodEquiv` and `ContainsX` follow Section 2 of the paper. The names that end in `HL` follow Hibi and Li, who turn the inequalities of the order polytope around, use only maximal chains, and multiply row vectors by matrices. The headline `conj_1_1_resolved` uses their definitions.
3. **The headline and the main theorems.** `conj_1_1_resolved`, `thm_1_2`, `thm_4_1`, `thm_4_1_binom`, `thm_4_1_sharp`, `cor_5_3`.
4. **The method.** `Switch`, `B`, `L`, `U`, `cellsS`, `cellsT`, `cellsR`, `delta` and `Transverse` are the notions of Section 3, `CrossingAt` and `XSwitch` those of Section 4.

## Results of other works

No theorem has a result of another work among its hypotheses. The library proves these results that the paper cites:

- Fourier's Proposition 5.2, arXiv:2609.23629v1, which is Proposition 3.4 of the paper (`prop_3_4`). For one step from the order polytope to the chain polytope, a "switch", there are two subdivisions `S` and `T` of a polytope `B`. The proposition says that they are transverse relative to every face of `B`. `Transverse` is Definition 3.3 of the paper. `def_3_3_unique_cells` proves that the cells in this definition exist and are unique.
- Fourier's Lemma 4.1, which is part of Lemma 3.2.
- A lemma of Casabella, Joswig and Kastner on dual graphs, used for Lemma 3.5.
- The theorem of Hibi and Li that `O(P)` and `C(P)` are unimodularly equivalent if `P` does not contain `X` (`thm_2_2_no_X`). For the other half of Theorem 2.2 see `sec2_containsX_not_unimod`.
- The theorem of Hibi, Li, Sahara and Shikama that `O(P)` and `C(P)` have the same number of edges (`sec1_edges_agree`).
- The textbook fact on face figures of polytopes (`HibiLi.Proofs.faceFigure`), used for Lemma 4.7. The faces of a polytope that strictly contain a face `E` correspond to the nonempty faces of another polytope, with all dimensions lowered by `dim E + 1`.

## Small differences in form

- Theorem 4.1 is stated with integer coefficients (`thm_4_1`) and with binomial coefficients (`thm_4_1_binom`).
- `Nat.choose` and the subtractions `n - 3`, `k - 2`, `n - 1` are those of natural numbers, where `0 - 1 = 0`. A poset that contains `X` has at least five elements, and `k ≥ 2` is a hypothesis where `k - 2` occurs, so the meaning stays the same. The same holds for `dim E - 2` in Lemma 4.2, where the hypothesis gives `dim E ≥ 2`, and for `dim B - dim E` in Lemma 4.7.
- The four parts of Lemma 3.5 have the transversality of the switch as a hypothesis. In the paper this is Proposition 3.4, here `prop_3_4`.
- `lemma_4_2` has the crossing hypothesis `CrossingAt` as one definition.
- In Theorem 1.2 the hypothesis `n ≥ 2` is kept, although the proof does not need it.

## Verification

The [main command](README.md#how-to-verify) checks the stored hashes, builds the library and asks Lean for the axioms of each theorem. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The list of axioms does not show the hypotheses of a theorem, so `scripts/audit.py` also checks that no statement names a result of the namespace `HibiLi.Cited`. This short command displays the compared theorems with their types:

```sh
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
