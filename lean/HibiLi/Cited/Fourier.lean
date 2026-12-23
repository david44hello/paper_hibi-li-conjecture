/-
HibiLi/Cited/Fourier.lean — the two results of G. Fourier, "The Hibi–Li face-number conjecture", arXiv:2609.23629v1
(2026), that the paper uses without proof, each in the narrowest form the paper uses.
The preprint is not yet refereed.  Lean proves both: Proposition 5.2 in HibiLi/Proofs/Transversality.lean, Lemma 4.1 in
HibiLi/Proofs/Fourier41.lean (along the heuristic after Lemma 3.2).  The source text of Lemma 4.1 is kept here.  Fourier's Theorem 1.1
and Proposition 6.1 are not hypotheses either: we derive them (as Fourier does).
Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import HibiLi.Defs.Switch
public import HibiLi.Proofs.Fourier41

@[expose] public section

namespace HibiLi.Cited

open HibiLi HibiLi.Switch

/-- **Fourier, Lemma 4.1** (= paper Lemma 3.2, first equality).  Source, verbatim: "One has (3)
`F_{O_{I∪{q},J\{q}}(P)} − F_{O_{I,J}(P)} = F_B + F_{S∨T} − F_S − F_T`."  The paper: "The subdivisions
`S`, `T` and `R`, the polynomials `F_𝒴` and the carriers are those of Fourier [Section 4]. … So Lemma 3.2 and
Proposition 3.4 below apply to them as stated."  (Fourier's Lemma 4.1 is this one equality; it is the first equality of
the paper's Lemma 3.2.)  PROVED in Lean, no cited input: `Proofs.Fourier41.fourier_lemma_4_1_proved`. -/
theorem fourier_lemma_4_1 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT :=
  Proofs.Fourier41.fourier_lemma_4_1_proved s

end HibiLi.Cited
