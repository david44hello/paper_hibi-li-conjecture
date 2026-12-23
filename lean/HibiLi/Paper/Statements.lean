/-
HibiLi/Paper/Statements.lean — every mathematical claim of the paper itself, one Lean statement each,
named by the paper's own numbering.  Each body links to a proof elsewhere.  No theorem has a result of another
work among its hypotheses.
Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import HibiLi.Defs.PaperDefs
public import HibiLi.Cited.Fourier
public import HibiLi.Cited.Others
public import HibiLi.Polytope.Connectivity
public import HibiLi.Proofs.CriterionProof
public import HibiLi.Proofs.Transversality
public import HibiLi.Proofs.EqualEdges
public import HibiLi.Proofs.OrderTheory
public import HibiLi.Proofs.FacePoly
public import HibiLi.Proofs.Summation
public import HibiLi.Proofs.SwitchFacts
public import HibiLi.Proofs.LU
public import HibiLi.Proofs.Prop31
public import HibiLi.Polytope.Pyramid
public import HibiLi.Example21.Result
public import HibiLi.Proofs.Lemma44
public import HibiLi.Proofs.LUPiecewise
public import HibiLi.Example21.Triangles
public import HibiLi.Proofs.Lemma48
public import HibiLi.Proofs.Lemma45
public import HibiLi.Polytope.CarrierInterior
public import HibiLi.Polytope.CarrierSum
public import HibiLi.Example21.ZeroOneResult
public import HibiLi.Proofs.Lemma36
public import HibiLi.Example21.VertexBijection
public import HibiLi.Polytope.Dimension
public import HibiLi.Polytope.Conventions
public import HibiLi.Polytope.Unimodular
public import HibiLi.Polytope.Affine
public import HibiLi.Polytope.Endpoints
public import HibiLi.Polytope.DeltaNonnegative
public import HibiLi.Proofs.Lemma46
public import HibiLi.Example21.SharpFamily
public import HibiLi.Proofs.Lemma42
public import HibiLi.Defs.ExtraDefs
public import HibiLi.Proofs.SmallClaims
public import HibiLi.Proofs.PyramidFacesIff
public import HibiLi.Proofs.Chain2Example
public import HibiLi.Proofs.Lemma45Full
public import HibiLi.Example21.OtherSwitches
public import HibiLi.Example21.CenterResult
public import HibiLi.Proofs.V060Claims
public import HibiLi.Polytope.RelintPartition
public import HibiLi.Proofs.R3Small
public import HibiLi.Proofs.QEPaper
public import HibiLi.Proofs.SPaperDefFull
public import HibiLi.Defs.Chain2
public import HibiLi.Polytope.AffinityCells
public import HibiLi.Proofs.MaxChainFinset
public import HibiLi.Proofs.AddV170
public import HibiLi.Proofs.AffineFace
public import HibiLi.Example21.ProperFacesAffine
public import HibiLi.Example21.NamedCells
public import HibiLi.Proofs.RoundJClaims
public import HibiLi.Proofs.Cov200Claims
public import HibiLi.Proofs.Fig2B
public import HibiLi.Proofs.Cov1
public import HibiLi.Proofs.Informal
public import HibiLi.Proofs.VerticalCount
public import HibiLi.Proofs.Steps42
public import HibiLi.Proofs.Steps46
public import HibiLi.Proofs.LinExtRows
public import HibiLi.Proofs.StepRows
public import HibiLi.Proofs.SubdivRows
public import HibiLi.Proofs.PyramidRows
public import HibiLi.Proofs.CoverageTail
public import HibiLi.Proofs.DeltaPyramid
public import HibiLi.Proofs.DeltaOrder
public import HibiLi.Proofs.Delta46
public import HibiLi.Proofs.DeltaCoefficient
public import HibiLi.Proofs.V450Small
public import HibiLi.Proofs.V450Rows
public import HibiLi.Proofs.Fourier41

@[expose] public section

universe u

namespace HibiLi.Paper

open HibiLi Polynomial Finset

/-! ### Which sentences of the paper have a theorem here

The paper is version 6.10 of November 17, 2026. Every numbered result has a theorem, and so do the other mathematical statements in the
text and the steps of the proofs that make a claim of their own. A comment says to which place of the paper its theorem belongs.
A comment that starts with "Supplement" or "Not in the paper" marks a theorem that the paper does not state.

Without a theorem are only
* sentences that report results of other papers and that the proofs do not use, among them the left column of Table 1, the left half of
  Figure 2 and the history of the conjecture,
* pointers to other documents, among them the expanded version of the paper,
* the outline of the proof in Section 1 and the sentences on what the paper takes from Fourier's preprint,
* the recalled proof of the lemma of Casabella, Joswig and Kastner in the proof of Lemma 3.5(ii). The library proves this lemma in another
  way (`HibiLi/Polytope/CJKProof.lean`).

### Cited results that the paper uses without proof

No theorem has a result of another work among its hypotheses.  The cited results that the paper uses are proved in Lean wherever Lean uses them:
* [Fourier, Proposition 5.2], which is Proposition 3.4: `prop_3_4` (`HibiLi/Proofs/Transversality.lean`).
* [HL, Theorem 2.1], if `P` does not contain `X`: proved with the map of Hibi and Li, `thm_2_2_no_X`
  (`HibiLi/Proofs/CriterionProof.lean`).  The other half follows from Theorem 4.1, `sec2_containsX_not_unimod`.
* [HLSS, Theorem 2.1], the number of edges: `sec1_edges_agree` (`HibiLi/Proofs/EqualEdges.lean`).
* The face figures of polytopes [Ziegler, Proposition 2.4 and Chapter 2]: proved in `HibiLi/Proofs/FaceFigure.lean`.
* [Fourier, Lemma 4.1] (the first equality of our Lemma 3.2): proved in Lean along the
  heuristic after Lemma 3.2 (`HibiLi/Proofs/Fourier41.lean`); `Cited.fourier_lemma_4_1` is a theorem.
* the standard facts on polytopes [Ziegler, Chapters 1–2]: Lean proves each fact it uses, for example
  that the relative interiors of the nonempty faces partition a polytope (`sec2_faces_relint_partition`). It
  derives from the face figures that a polytope of dimension at least 1 has a facet
  (`sec4_facet_vertex_outside`).
* Stanley's vertex description [Stanley, Corollary 1.3 and Theorem 2.2]: `sec2_stanley_vertices`.
* [HL, Lemma 1.1] (the facets of `O(P)` and `C(P)`): Lean does not use the general statement; it proves
  the two counts the paper draws from it, `8` and `9` facets for `X`: `ex_2_1_facet_counts`.
* [CJK, Lemma 2]: proved, `lemma_3_5_ii_dual_graph` (see above).
-/

/-! ## Section 1 (introduction) and Section 2 (definitions and examples) -/

/-- Sections 1 and 2. `O(P)` and `C(P)` are convex hulls of finitely many points with coordinates 0 and 1. Both have dimension `|P|`. -/
theorem sec1_zero_one_polytopes (P : Type*) [Fintype P] [PartialOrder P] :
    (∃ S : Finset (P → ℝ), (∀ v ∈ S, ∀ p, v p = 0 ∨ v p = 1) ∧ orderPolytope P = convexHull ℝ (S : Set (P → ℝ))) ∧
    (∃ S : Finset (P → ℝ), (∀ v ∈ S, ∀ p, v p = 0 ∨ v p = 1) ∧ chainPolytope P = convexHull ℝ (S : Set (P → ℝ))) ∧
    adim (orderPolytope P) = Fintype.card P ∧ adim (chainPolytope P) = Fintype.card P :=
  sec1_zero_one_polytopes_proved P

/-- Section 1. `O(P)` and `C(P)` have the same number of vertices. -/
theorem sec1_same_vertices (P : Type*) [Fintype P] [PartialOrder P] :
    fNum (orderPolytope P) 0 = fNum (chainPolytope P) 0 :=
  sec1_same_vertices_proved P

open HibiLi Proofs Finset

/-- Section 2, order and chain polytopes. Taking the minimal elements maps the upper sets of `P` one-to-one onto the antichains. The inverse sends an antichain
`A` to the set of all elements that are `≥` some element of `A`. Both polytopes have finitely many vertices, and the same number of them. -/
theorem sec1_upper_antichain_bij (P : Type*) [Fintype P] [PartialOrder P] :
    (∀ S : Set P, IsUpperSet S →
      IsAntichain (· ≤ ·) {p | Minimal (· ∈ S) p} ∧ {r | ∃ p ∈ {p | Minimal (· ∈ S) p}, p ≤ r} = S) ∧
    (∀ A : Set P, IsAntichain (· ≤ ·) A →
      IsUpperSet {r | ∃ p ∈ A, p ≤ r} ∧ {p | Minimal (· ∈ {r | ∃ p ∈ A, p ≤ r}) p} = A) ∧
    fNum (orderPolytope P) 0 = fNum (chainPolytope P) 0 ∧
    (faces (orderPolytope P) 0).Finite ∧ (faces (chainPolytope P) 0).Finite :=
  ⟨(sec1_upper_antichain_bij_proved P).1, (sec1_upper_antichain_bij_proved P).2.1,
    (sec1_upper_antichain_bij_proved P).2.2,
    (orderPolytope_isPolytope P).finite_faces.subset fun _ h => h.1,
    (chainPolytope_isPolytope P).finite_faces.subset fun _ h => h.1⟩

/-- Section 2, footnote on the definition of Hibi and Li. Their order polytope is the image of `O(P)` under `v ↦ 1 - v`, and the two are unimodularly
equivalent. -/
theorem sec2_footnote_HL_convention (P : Type*) [Fintype P] [PartialOrder P] [DecidableEq P] :
    orderPolytopeHL P = (fun v => (fun _ => (1 : ℝ)) - v) '' orderPolytope P ∧
    UnimodEquiv (orderPolytope P) (orderPolytopeHL P) :=
  sec2_footnote_HL_convention_proved P

/-- Supplement to Section 2. The chain polytope of Hibi and Li, which uses only maximal chains, is `C(P)`. -/
theorem sec2_HL_chain_convention (P : Type*) [Fintype P] [PartialOrder P] :
    chainPolytopeHL P = chainPolytope P :=
  sec2_HL_chain_convention_proved P

/-- Supplement to Section 2. The unimodular equivalence of Hibi and Li, with row vectors, is that of the paper, with column vectors. -/
theorem sec2_HL_unimod_convention {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Set (ι → ℝ)) :
    UnimodEquivHL Q Q' ↔ UnimodEquiv Q Q' :=
  sec2_HL_unimod_convention_proved Q Q'

/-- Section 2. Unimodularly equivalent sets have the same face numbers. -/
theorem sec2_unimod_same_fvector {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Set (ι → ℝ))
    (h : UnimodEquiv Q Q') (j : ℕ) : fNum Q j = fNum Q' j :=
  h.fNum_eq j

/-- Section 2. For an integral matrix `M` with determinant `±1` and an integral vector `w` the map `v ↦ Mv + w` is an affine bijection. It maps the faces of
dimension `j` of every set `Q` one-to-one onto those of the image of `Q`. -/
theorem sec2_unimod_faces {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hM : M.det = 1 ∨ M.det = -1) (w : ι → ℤ) :
    ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      (f : (ι → ℝ) → (ι → ℝ)) = (fun v => (M.map (Int.cast : ℤ → ℝ)).mulVec v + (fun i => (w i : ℝ))) ∧
      ∀ (Q : Set (ι → ℝ)) (j : ℕ), faces (f '' Q) j = (fun F => f '' F) '' faces Q j ∧
        Set.InjOn (fun F => f '' F) (faces Q j) :=
  Proofs.AddV170.unimod_faces_proved M hM w

/-- Section 1, a theorem of Hibi, Li, Sahara and Shikama. `O(P)` and `C(P)` have the same number of edges. -/
theorem sec1_edges_agree (P : Type u) [Fintype P] [PartialOrder P] :
    fNum (orderPolytope P) 1 = fNum (chainPolytope P) 1 := by
  classical
  rw [sec2_unimod_same_fvector _ _ (sec2_footnote_HL_convention P).2 1, Proofs.equal_edges P,
    sec2_HL_chain_convention P]

/-- Section 1. Elements `a, b, c, g, h` of `P` that form a copy of `X` give an order embedding of `X` into `P`. -/
theorem sec1_X_copy_induced {P : Type*} [PartialOrder P] {a b c g h : P} (hX : IsXCopy a b c g h) :
    ∃ f : XElem ↪o P, f XElem.a = a ∧ f XElem.b = b ∧ f XElem.c = c ∧ f XElem.g = g ∧ f XElem.h = h :=
  Proofs.sec1_X_copy_induced_proved hX

/-- Section 1. `P` contains `X` if and only if there is an order embedding of `X` into `P`, and if and only if some subset of `P` with the induced order is
isomorphic to `X`. -/
theorem sec1_containsX_iff (P : Type*) [PartialOrder P] :
    (ContainsX P ↔ Nonempty (XElem ↪o P)) ∧ (ContainsX P ↔ ∃ S : Set P, Nonempty (XElem ≃o S)) :=
  ⟨Proofs.AddV170.containsX_iff_embedding_proved P, Proofs.AddV170.containsX_iff_subposet_proved P⟩

/-- Figure 1. The poset `P_7` is `X` with two new least elements, added one after the other. It has 7 elements, contains `X` and attains the bound of Theorem
4.1 for `n = 7`. -/
theorem fig1_P7 :
    sharpFamily 2 = WithBot (WithBot XElem) ∧
    Fintype.card (sharpFamily 2) = 7 ∧ ContainsX (sharpFamily 2) ∧
    facePoly (chainPolytope (sharpFamily 2)) - facePoly (orderPolytope (sharpFamily 2)) = gapPoly 7 :=
  Proofs.V450.fig1_P7_proved

/-- Figure 2. A poset with at most four elements does not contain `X`. -/
theorem fig_beforeafter_no_X (P : Type*) [Fintype P] [PartialOrder P] (hP : Fintype.card P ≤ 4) :
    ¬ ContainsX P :=
  Proofs.V450.fig_beforeafter_no_X_proved P hP

/-- Section 3, the example after Proposition 3.1. For the chain with two elements `F_{O(P)} = F_{C(P)} = 3 + 3t + t²`. -/
theorem sec2_chain2_triangles :
    facePoly (orderPolytope Chain2) = 3 + 3 * X + X ^ 2 ∧
    facePoly (chainPolytope Chain2) = 3 + 3 * X + X ^ 2 :=
  sec2_chain2_triangles_proved

/-- Example 2.1. The face numbers in dimensions 0 to 5 are `8, 24, 34, 24, 8, 1` for `O(X)` and `8, 24, 35, 26, 9, 1` for `C(X)`. There are no faces of larger
dimension. The paper prints only the differences and the numbers of facets. -/
theorem ex_2_1 (k : ℕ) :
    fNum (orderPolytope XElem) k = [8, 24, 34, 24, 8, 1].getD k 0 ∧
    fNum (chainPolytope XElem) k = [8, 24, 35, 26, 9, 1].getD k 0 :=
  ex_2_1_proved k

/-- Example 2.1, the comparison. `O(X)` has 8 facets and `C(X)` has 9. The two polytopes have the same numbers of faces of dimension 0, 1 and 5. `C(X)` has one
more face of dimension 2, two more of dimension 3 and one more of dimension 4. -/
theorem ex_2_1_v180 :
    fNum (orderPolytope XElem) 4 = 8 ∧ fNum (chainPolytope XElem) 4 = 9 ∧
    fNum (orderPolytope XElem) 0 = fNum (chainPolytope XElem) 0 ∧
    fNum (orderPolytope XElem) 1 = fNum (chainPolytope XElem) 1 ∧
    fNum (orderPolytope XElem) 5 = fNum (chainPolytope XElem) 5 ∧
    fNum (chainPolytope XElem) 2 = fNum (orderPolytope XElem) 2 + 1 ∧
    fNum (chainPolytope XElem) 3 = fNum (orderPolytope XElem) 3 + 2 ∧
    fNum (chainPolytope XElem) 4 = fNum (orderPolytope XElem) 4 + 1 := by
  simp only [(ex_2_1 0).1, (ex_2_1 0).2, (ex_2_1 1).1, (ex_2_1 1).2, (ex_2_1 2).1, (ex_2_1 2).2, (ex_2_1 3).1,
    (ex_2_1 3).2, (ex_2_1 4).1, (ex_2_1 4).2, (ex_2_1 5).1, (ex_2_1 5).2]
  decide

/-- Example 2.1, the facets. `X` has 2 minimal and 2 maximal elements, 4 cover relations, 5 elements and 4 maximal chains. `O(X)` has `2+2+4 = 8` facets and
`C(X)` has `5+4 = 9`. -/
theorem ex_2_1_facet_counts :
    {x : XElem | IsMin x}.ncard = 2 ∧ {x : XElem | IsMax x}.ncard = 2 ∧
    {p : XElem × XElem | p.1 ⋖ p.2}.ncard = 4 ∧ Fintype.card XElem = 5 ∧
    {K : Finset XElem | IsMaxChain (· ≤ ·) (K : Set XElem)}.ncard = 4 ∧
    fNum (orderPolytope XElem) 4 = 2 + 2 + 4 ∧ fNum (chainPolytope XElem) 4 = 5 + 4 := by
  have hmin : {x : XElem | IsMin x} = ↑({XElem.a, XElem.b} : Finset XElem) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, IsMin]
    revert x
    decide
  have hmax : {x : XElem | IsMax x} = ↑({XElem.g, XElem.h} : Finset XElem) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, IsMax]
    revert x
    decide
  have hcov : {p : XElem × XElem | p.1 ⋖ p.2} =
      ↑({(XElem.a, XElem.c), (XElem.b, XElem.c), (XElem.c, XElem.g), (XElem.c, XElem.h)} :
        Finset (XElem × XElem)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, CovBy, lt_iff_le_not_ge, Prod.mk.injEq]
    revert x y
    decide
  have hchains : {K : Finset XElem | IsMaxChain (· ≤ ·) (K : Set XElem)} =
      ↑(Finset.univ.filter fun K : Finset XElem =>
        (∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x) ∧ ∀ z, (∀ y ∈ K, z ≤ y ∨ y ≤ z) → z ∈ K) := by
    ext K
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Proofs.isMaxChain_finset_iff]
  rw [hmin, hmax, hcov, hchains, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Set.ncard_coe_finset, (ex_2_1 4).1, (ex_2_1 4).2]
  decide

/-- Example 2.1. `O(X)` and `C(X)` are not unimodularly equivalent. -/
theorem sec1_X_not_unimod : ¬ UnimodEquiv (orderPolytope XElem) (chainPolytope XElem) := by
  intro h
  have h4 := sec2_unimod_same_fvector _ _ h 4
  rw [(ex_2_1 4).1, (ex_2_1 4).2] at h4
  simp at h4

/-- Theorem 2.2, one half (Hibi and Li). If `P` does not contain `X`, then `O(P)` and `C(P)` are unimodularly equivalent. The whole theorem is `thm_2_2`. -/
theorem thm_2_2_no_X (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (hX : ¬ ContainsX P) : UnimodEquiv (orderPolytope P) (chainPolytope P) := by
  have hfoot := (sec2_footnote_HL_convention P).2
  have h := unimodEquivHL_of_not_containsX P hX
  rw [sec2_HL_chain_convention P, sec2_HL_unimod_convention] at h
  exact hfoot.trans h

/-- Section 2, pyramids. Let `v` be a point outside the affine hull of a polytope `Q`. The nonempty faces of the pyramid `conv(Q ∪ {v})` are the nonempty faces
of `Q`, the set `{v}`, and the pyramids over the nonempty faces of `Q`. -/
theorem sec2_pyramid_faces {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q) (v : ι → ℝ)
    (hv : v ∉ affineSpan ℝ Q) (F : Set (ι → ℝ)) :
    IsFace (convexHull ℝ (insert v Q)) F ↔
      IsFace Q F ∨ F = {v} ∨ ∃ G, IsFace Q G ∧ F = convexHull ℝ (insert v G) :=
  Proofs.sec2_pyramid_faces_proved Q hQ v hv F

/-- Section 2, pyramids, with dimensions. The faces of the pyramid over `Q` with apex `o` are those of `sec2_pyramid_faces`. The pyramid over a face `G` of `Q`
has dimension `dim G + 1` and meets `Q` in `G`. No face of `Q` contains `o`, and all these faces of the pyramid are different. -/
theorem sec2_pyramid_faces_full {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q)
    (o : ι → ℝ) (ho : o ∉ affineSpan ℝ Q) :
    (∀ F, IsFace (convexHull ℝ (insert o Q)) F ↔
      IsFace Q F ∨ F = {o} ∨ ∃ G, IsFace Q G ∧ F = convexHull ℝ (insert o G)) ∧
    (∀ G, IsFace Q G → adim (convexHull ℝ (insert o G)) = adim G + 1) ∧
    (∀ G, IsFace Q G → o ∉ G) ∧
    (∀ G, IsFace Q G → convexHull ℝ (insert o G) ∩ Q = G) ∧
    Set.InjOn (fun G => convexHull ℝ (insert o G)) {G | IsFace Q G} ∧
    (∀ G G', IsFace Q G → IsFace Q G' → convexHull ℝ (insert o G) ≠ G') ∧
    (∀ G, IsFace Q G → G ≠ {o}) ∧
    (∀ G, IsFace Q G → convexHull ℝ (insert o G) ≠ {o}) :=
  sec2_pyramid_faces_full_proved Q hQ o ho

open HibiLi.Proofs.Cov200 in
/-- Section 2, faces. Let finitely many inequalities `l i ≤ c i` hold on `Q`. All of them are equalities at a point of `Q` if and only if their sum is an
equality there. If there is such a point, these points form a face of `Q`. -/
theorem sec2_valid_inequalities_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (Q : Set E) (s : Finset ι) (l : ι → StrongDual ℝ E) (c : ι → ℝ)
    (hvalid : ∀ i ∈ s, ∀ x ∈ Q, l i x ≤ c i) :
    (∀ x ∈ Q, (∑ i ∈ s, l i) x ≤ ∑ i ∈ s, c i) ∧
      {x ∈ Q | ∀ i ∈ s, l i x = c i} = {x ∈ Q | (∑ i ∈ s, l i) x = ∑ i ∈ s, c i} ∧
      ({x ∈ Q | ∀ i ∈ s, l i x = c i}.Nonempty → IsFace Q {x ∈ Q | ∀ i ∈ s, l i x = c i}) :=
  valid_tight_face_proved Q s l c hvalid

/-- Section 2, pyramids. `F_{pyr(Q)}(t) = 1 + (1+t) F_Q(t)` for a polytope `Q` and an apex outside its affine hull. -/
theorem eq_1_pyramid {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q) (v : ι → ℝ)
    (hv : v ∉ affineSpan ℝ Q) :
    facePoly (convexHull ℝ (insert v Q)) = 1 + (1 + X) * facePoly Q :=
  eq_1_pyramid_proved Q hQ v hv

/-! ### Section 2: further sentences and proof steps -/

/-- Section 2, faces. Every point of a polytope lies in the relative interior of exactly one nonempty face. -/
theorem sec2_faces_relint_partition {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q) (u : ι → ℝ)
    (hu : u ∈ Q) : ∃! F, IsFace Q F ∧ u ∈ intrinsicInterior ℝ F :=
  Proofs.Cov1.faces_relint_partition Q hQ u hu

/-- Section 2, a result of Stanley, proved here. The vertices of `O(P)` are the indicator vectors of the upper sets of `P`, and those of `C(P)` are the
indicator vectors of the antichains. -/
theorem sec2_stanley_vertices (P : Type*) [Fintype P] [PartialOrder P] :
    faces (orderPolytope P) 0 = (fun S : Set P => ({S.indicator 1} : Set (P → ℝ))) '' {S | IsUpperSet S} ∧
    faces (chainPolytope P) 0 =
      (fun A : Set P => ({A.indicator 1} : Set (P → ℝ))) '' {A | IsAntichain (· ≤ ·) A} :=
  ⟨Proofs.Cov1.stanley_order P, Proofs.Cov1.stanley_chain P⟩

/-- Example 2.1. `t² + 2t³ + t⁴ = t²(1+t)²`, the bound of Theorem 4.1 for `n = 5`, the number of elements of `X`. -/
theorem ex_2_1_x_gap : (X ^ 2 + 2 * X ^ 3 + X ^ 4 : ℤ[X]) = gapPoly 5 ∧ Fintype.card XElem = 5 :=
  Proofs.sec5_x_gap

open Classical Filter Topology in
/-- Section 2, pyramids. An affine function on the affine hull of a nonempty set `Q` extends to an affine function on the whole space with any given value at a
point `o` outside this hull. -/
theorem sec2_pyramid_extend {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ))
    [Nonempty (affineSpan ℝ Q)] (o : ι → ℝ) (ho : o ∉ affineSpan ℝ Q)
    (f : affineSpan ℝ Q →ᵃ[ℝ] ℝ) (c : ℝ) :
    ∃ g : (ι → ℝ) →ᵃ[ℝ] ℝ, (∀ y : affineSpan ℝ Q, g y = f y) ∧ g o = c :=
  Proofs.sec2_pyramid_extend Q o ho f c

open Classical Filter Topology in
/-- Section 2, pyramids. Let `g` be an affine function that is nonnegative on the polytope `Q` and vanishes in `Q` exactly on the face `G`. If `g(o) = 1`, then
`g ≥ 0` on the pyramid with apex `o`, with equality exactly on `G`. If `g(o) = 0`, then `g ≥ 0` on the pyramid, with equality exactly on the pyramid over `G`.
-/
theorem sec2_pyramid_cut {ι : Type*} (Q : Set (ι → ℝ)) (V : Finset (ι → ℝ))
    (hQ : Q = convexHull ℝ ↑V) (o : ι → ℝ) (ho : o ∉ affineSpan ℝ Q)
    (G : Set (ι → ℝ)) (g : (ι → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ x ∈ Q, 0 ≤ g x)
    (hG : {x ∈ Q | g x = 0} = G) (hGface : IsFace Q G) :
    (g o = 1 → (∀ x ∈ convexHull ℝ (insert o Q), 0 ≤ g x) ∧
      {x ∈ convexHull ℝ (insert o Q) | g x = 0} = G) ∧
    (g o = 0 → (∀ x ∈ convexHull ℝ (insert o Q), 0 ≤ g x) ∧
      {x ∈ convexHull ℝ (insert o Q) | g x = 0} = convexHull ℝ (insert o G)) :=
  Proofs.sec2_pyramid_cut_valid Q V hQ o ho G g hg hG hGface

/-- Section 2, pyramids. An affine function that is 1 on the polytope `Q` and 0 at the apex `o` vanishes on the pyramid only at `o`. -/
theorem sec2_pyramid_apex_cut {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (V : Finset (ι → ℝ))
    (hQ : Q = convexHull ℝ ↑V) (o : ι → ℝ) (ho : o ∉ affineSpan ℝ Q) (g : (ι → ℝ) →ᵃ[ℝ] ℝ)
    (hg1 : ∀ x ∈ Q, g x = 1) (hgo : g o = 0) :
    {x ∈ convexHull ℝ (insert o Q) | g x = 0} = {o} :=
  Proofs.sec2_pyramid_apex_cut Q V hQ o ho g hg1 hgo

/-- Section 2, pyramids. Let `F` be a face of the pyramid over the polytope `Q` with apex `o`. Every vertex of `F` is `o` or a vertex of `Q`. If `F ∩ Q` is not
empty, it is a face of `Q`. -/
theorem sec2_pyramid_face_parts {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (V : Finset (ι → ℝ)) (hQ : Q = convexHull ℝ ↑V)
    (o : ι → ℝ) (ho : o ∉ affineSpan ℝ Q) (F : Set (ι → ℝ)) :
    IsFace (convexHull ℝ (insert o Q)) F →
      (∀ v, IsFace F {v} → v = o ∨ IsFace Q {v}) ∧ ((F ∩ Q).Nonempty → IsFace Q (F ∩ Q)) :=
  Proofs.sec2_pyramid_face_parts Q V hQ o ho F

/-! ## Section 3 (cited input: Fourier's chain–order polytopes) -/

open Classical Filter Topology in
/-- Section 2, pyramids. Let `F` be a face of the pyramid over the polytope `Q` with apex `o`, and `G = F ∩ Q`. If `G` is not empty, it is a face of the
pyramid, and its vertices are those of `F` other than `o`. If `o ∉ F`, then `F = G`. If `G` is empty, then `F = {o}`. Otherwise `F` is the pyramid over `G`. -/
theorem sec2_pyramid_face_cases {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ))
    (V : Finset (ι → ℝ)) (hQ : Q = convexHull ℝ ↑V) (o : ι → ℝ)
    (ho : o ∉ affineSpan ℝ Q) (F : Set (ι → ℝ))
    (hF : IsFace (convexHull ℝ (insert o Q)) F) :
    ((F ∩ Q).Nonempty → IsFace (convexHull ℝ (insert o Q)) (F ∩ Q) ∧
      ∀ v, IsFace (F ∩ Q) {v} ↔ IsFace F {v} ∧ v ≠ o) ∧
    (o ∉ F → F = F ∩ Q) ∧ (F ∩ Q = ∅ → F = {o}) ∧
    (o ∈ F → (F ∩ Q).Nonempty → F = convexHull ℝ (insert o (F ∩ Q))) :=
  Proofs.sec2_pyramid_face_cases Q V hQ o ho F hF

/-- Section 3, chain-order polytopes. `O_∅(P) = O(P)` and `O_P(P) = C(P)`. -/
theorem sec3_endpoints (P : Type*) [Fintype P] [PartialOrder P] :
    chainOrderPolytope P ∅ = orderPolytope P ∧ chainOrderPolytope P Set.univ = chainPolytope P :=
  ⟨chainOrderPolytope_empty P, chainOrderPolytope_univ P⟩

/-- Section 3, chain-order polytopes. The definition with `y_r ≤ y_{r'}` for `r < r'`, as in the paper, gives the same set as `chainOrderPolytope`, which has `r
≤ r'`. -/
theorem sec3_def_v190 (P : Type*) [Fintype P] [PartialOrder P] (I : Set P) :
    {x : P → ℝ | (∀ p ∈ I, 0 ≤ x p) ∧
       (∀ r ∉ I, 0 ≤ x r ∧ x r ≤ 1) ∧
       (∀ r r', r ∉ I → r' ∉ I → r < r' → x r ≤ x r') ∧
       (∀ r ∉ I, ∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → (∀ p ∈ K, p < r) → ∑ p ∈ K, x p ≤ x r) ∧
       (∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → ∑ p ∈ K, x p ≤ 1)} = chainOrderPolytope P I := by
  ext x
  simp only [chainOrderPolytope, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, fun r r' hr hr' hle => ?_, h4, h5⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact h3 r r' hr hr' hlt
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun r r' hr hr' hlt => h3 r r' hr hr' hlt.le, h4, h5⟩

/-- Section 3, chain-order polytopes. For an order ideal `I` the set `O_I(P)` is a polytope of dimension `|P|`. -/
theorem sec3_dim (P : Type*) [Fintype P] [PartialOrder P] (I : Set P) (hI : IsLowerSet I) :
    IsPolytope (chainOrderPolytope P I) ∧ adim (chainOrderPolytope P I) = Fintype.card P :=
  sec3_dim_proved P I hI

/-- Section 3, chain-order polytopes, the point that gives the dimension. Let `r_1, …, r_m` be a linear extension of `J`. The point with `x_p = 1/(4|P|)` for `p
∈ I` and `y_{r_i} = 1/2 + i/(4m)` satisfies all inequalities of `O_I(P)` strictly. Its sums over chains in `I` are at most `|I|/(4|P|) ≤ 1/4`. In Lean `e i` is
`r_{i+1}`. -/
theorem sec3_strict_point_v200 (P : Type*) [Fintype P] [PartialOrder P] (I : Set P) [DecidablePred (· ∈ I)] (m : ℕ)
    (e : Fin m ≃ {r : P // r ∉ I}) (hext : ∀ i j : Fin m, (e i : P) < e j → i < j) :
    let pt : P → ℝ := fun p =>
      if hp : p ∈ I then 1 / (4 * Fintype.card P) else 1 / 2 + (((e.symm ⟨p, hp⟩ : ℕ) : ℝ) + 1) / (4 * m)
    (∀ p ∈ I, 0 < pt p) ∧ (∀ r ∉ I, 0 < pt r ∧ pt r < 1) ∧
    (∀ r r', r ∉ I → r' ∉ I → r < r' → pt r < pt r') ∧
    (∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → ∑ p ∈ K, pt p ≤ 1 / 4) ∧
    (∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → ∑ p ∈ K, pt p ≤ (I.ncard : ℝ) / (4 * Fintype.card P)) ∧
    (I.ncard : ℝ) / (4 * Fintype.card P) ≤ 1 / 4 ∧
    (∀ r ∉ I, ∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → (∀ p ∈ K, p < r) → ∑ p ∈ K, pt p < pt r) ∧
    (∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → ∑ p ∈ K, pt p < 1) :=
  sec3_strict_point_v200_proved P I m e hext

/-- Section 3, chain-order polytopes. `O_I(P)` lies in `[0,1]^P`. -/
theorem sec3_in_unit_cube (P : Type*) [Fintype P] [PartialOrder P] (I : Set P) :
    chainOrderPolytope P I ⊆ {x | ∀ p, 0 ≤ x p ∧ x p ≤ 1} :=
  fun _ hx p => chainOrderPolytope_coordinate_bounds P I hx p

/-- Section 3, the base of a switch. `B` is a polytope of dimension `|P| - 1`. -/
theorem sec3_B_dim {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    IsPolytope s.B ∧ adim s.B + 1 = Fintype.card P :=
  Proofs.sec3_B_dim_proved s

/-- Section 3, the switch of `q`. `I ∪ {q}` is an order ideal of `P`. -/
theorem sec3_insert_isLowerSet {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    IsLowerSet (insert s.q s.I) :=
  Proofs.insert_isLowerSet s

/-- Section 3, the switch of `q`. `I` is an order ideal of `P' = P \ {q}`. -/
theorem sec3_I_ideal_of_P' {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) : IsLowerSet s.I' :=
  Proofs.I'_isLowerSet s

/-- Section 3, the switch of `q`. Every `r > q` lies in `J \ {q}`. -/
theorem sec3_gt_q_mem_J {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) {r : P} (hr : s.q < r) :
    r ∉ s.I ∧ r ≠ s.q :=
  ⟨Proofs.not_mem_I_of_gt s hr, hr.ne'⟩

/-- Section 3, the functions `L` and `U`. `0 ≤ L ≤ U ≤ 1` on `B`. `L` is convex and `U` is concave. -/
theorem sec3_L_U {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ u ∈ s.B, 0 ≤ s.L u ∧ s.L u ≤ s.U u ∧ s.U u ≤ 1) ∧ ConvexOn ℝ Set.univ s.L ∧
    ConcaveOn ℝ Set.univ s.U :=
  ⟨fun _ hu => Proofs.L_U_bounds s hu, Proofs.L_convex s, Proofs.U_concave s⟩

/-- Section 3, the functions `L` and `U`. `L` is the maximum of finitely many affine functions, and `U` is the minimum of finitely many affine functions. -/
theorem sec3_L_U_piecewise {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∃ (fs : Finset ((s.P' → ℝ) →ᵃ[ℝ] ℝ)) (h : fs.Nonempty), ∀ u, s.L u = fs.sup' h (fun f => f u)) ∧
    (∃ (gs : Finset ((s.P' → ℝ) →ᵃ[ℝ] ℝ)) (h : gs.Nonempty), ∀ u, s.U u = gs.inf' h (fun g => g u)) :=
  Proofs.sec3_L_U_piecewise_proved s

/-- Proposition 3.1. A point `x` lies in `O_I(P)` if and only if its part `u` without the coordinate of `q` lies in `B` and `L(u) ≤ x_q ≤ U(u)`. It lies in
`O_{I∪{q}}(P)` if and only if `u ∈ B` and `0 ≤ x_q ≤ U(u) - L(u)`. -/
theorem prop_3_1 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (x : P → ℝ) :
    (x ∈ chainOrderPolytope P s.I ↔
      (fun p : s.P' => x p.1) ∈ s.B ∧ s.L (fun p => x p.1) ≤ x s.q ∧ x s.q ≤ s.U (fun p => x p.1)) ∧
    (x ∈ chainOrderPolytope P (insert s.q s.I) ↔
      (fun p : s.P' => x p.1) ∈ s.B ∧ 0 ≤ x s.q ∧ x s.q ≤ s.U (fun p => x p.1) - s.L (fun p => x p.1)) :=
  Proofs.prop_3_1_proved s x

/-- Section 3, the example after Proposition 3.1. The chain `0 < 1` has a switch with `I = {0}` and `q = 1`. Its base is `[0,1]`, `L` is the coordinate and `U =
1`. The polytope is `O(P)` before the switch and `C(P)` after it. -/
theorem sec3_chain2_example :
    ∃ s : Switch Chain2, s.I = {0} ∧ s.q = 1 ∧ s.B = {u | ∀ p, 0 ≤ u p ∧ u p ≤ 1} ∧
      (∀ u ∈ s.B, ∀ p, s.L u = u p ∧ s.U u = 1) ∧
      chainOrderPolytope Chain2 s.I = orderPolytope Chain2 ∧
      chainOrderPolytope Chain2 (insert s.q s.I) = chainPolytope Chain2 :=
  Proofs.sec3_chain2_example_proved

/-- Section 3, the example after Lemma 3.2. Take the chain `0 < 1` and the switch with `I = ∅`, `q = 0` or the one with `I = {0}`, `q = 1`. `L` and `U` are
affine on `B`. The cells of `S`, of `T` and of `R` are the nonempty faces of `B`. So `F_B + F_R - F_S - F_T = 0`, and the face polynomial does not change. -/
theorem sec3_chain2_cells_faces :
    ∀ s : Switch Chain2, (s.I = ∅ ∧ s.q = 0) ∨ (s.I = {0} ∧ s.q = 1) →
      AffineOn s.L s.B ∧ AffineOn s.U s.B ∧
      s.cellsS = {C | IsFace s.B C} ∧ s.cellsT = {C | IsFace s.B C} ∧ s.cellsR = {C | IsFace s.B C} ∧
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT = 0 ∧
      facePoly (chainOrderPolytope Chain2 (insert s.q s.I)) - facePoly (chainOrderPolytope Chain2 s.I) = 0 :=
  fun s hs => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sec3_chain2_cells_faces_proved s hs
    exact ⟨h1, h2, h3, h4, h5, h6, (Cited.fourier_lemma_4_1 s).trans h6⟩

/-- Section 3, the example after Proposition 3.1, for every poset. If `I` is an order ideal and `q` is a minimal element of `P`, then `O_{I∪{q}}(P) = O_I(P)`.
-/
theorem sec3_minimal_switch (P : Type*) [Fintype P] [PartialOrder P] (I : Set P) (hI : IsLowerSet I) (q : P)
    (hq : IsMin q) : chainOrderPolytope P (insert q I) = chainOrderPolytope P I := by
  by_cases hqI : q ∈ I
  · rw [Set.insert_eq_of_mem hqI]
  have hinc : ∀ p ∈ I, ¬ p < q ∧ ¬ q < p := fun p hp =>
    ⟨fun h => hq.not_lt h, fun h => hqI (hI h.le hp)⟩
  have hnot : ∀ r, r ≠ q → r ∉ I → r ∉ insert q I := fun r hrq hrI h =>
    (Set.mem_insert_iff.1 h).elim hrq hrI
  have hchain_q : ∀ K : Finset P, (↑K ⊆ insert q I) → IsChainSet P K → q ∈ K → K = {q} := by
    intro K hK hc hqK
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hpK
      by_contra hpq
      have hpI : p ∈ I := (Set.mem_insert_iff.1 (hK (Finset.mem_coe.2 hpK))).resolve_left hpq
      rcases hc (Finset.mem_coe.2 hpK) (Finset.mem_coe.2 hqK) hpq with h | h
      · exact (hinc p hpI).1 (lt_of_le_of_ne h hpq)
      · exact (hinc p hpI).2 (lt_of_le_of_ne h (Ne.symm hpq))
    · intro hpq
      rw [hpq]
      exact hqK
  have hsub : ∀ K : Finset P, (↑K ⊆ insert q I) → q ∉ K → (↑K ⊆ I) := fun K hK hqK p hp =>
    (Set.mem_insert_iff.1 (hK hp)).resolve_left fun h => hqK (by rw [← h]; exact Finset.mem_coe.1 hp)
  have hsingle : (↑({q} : Finset P) : Set P) ⊆ insert q I := by simp
  have hsingle_chain : IsChainSet P {q} := by simp [IsChainSet]
  ext x
  simp only [chainOrderPolytope, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun p hp => h1 p (Set.mem_insert_of_mem q hp), fun r hr => ?_, fun r r' hr hr' hle => ?_,
      fun r hr K hKI hKc hlt => ?_, fun K hKI hKc => h5 K (hKI.trans (Set.subset_insert q I)) hKc⟩
    · by_cases hrq : r = q
      · rw [hrq]
        have h := h5 {q} hsingle hsingle_chain
        rw [Finset.sum_singleton] at h
        exact ⟨h1 q (Set.mem_insert q I), h⟩
      · exact h2 r (hnot r hrq hr)
    · by_cases hrq : r = q
      · rw [hrq]
        rw [hrq] at hle
        by_cases hr'q : r' = q
        · rw [hr'q]
        · have h := h4 r' (hnot r' hr'q hr') {q} hsingle hsingle_chain
            (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact lt_of_le_of_ne hle (Ne.symm hr'q))
          rwa [Finset.sum_singleton] at h
      · by_cases hr'q : r' = q
        · rw [hr'q] at hle
          exact absurd (le_antisymm hle (hq hle)) hrq
        · exact h3 r r' (hnot r hrq hr) (hnot r' hr'q hr') hle
    · by_cases hrq : r = q
      · rw [hrq]
        rw [hrq] at hlt
        have h0 : ∑ p ∈ K, x p = 0 := Finset.sum_eq_zero fun p hp => absurd (hlt p hp) hq.not_lt
        rw [h0]
        exact h1 q (Set.mem_insert q I)
      · exact h4 r (hnot r hrq hr) K (hKI.trans (Set.subset_insert q I)) hKc hlt
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hout : ∀ r, r ∉ insert q I → r ∉ I := fun r hr h => hr (Set.mem_insert_of_mem q h)
    refine ⟨fun p hp => ?_, fun r hr => h2 r (hout r hr),
      fun r r' hr hr' hle => h3 r r' (hout r hr) (hout r' hr') hle, fun r hr K hKI hKc hlt => ?_,
      fun K hKI hKc => ?_⟩
    · rcases Set.mem_insert_iff.1 hp with hpq | hpI
      · rw [hpq]
        exact (h2 q hqI).1
      · exact h1 p hpI
    · by_cases hqK : q ∈ K
      · rw [hchain_q K hKI hKc hqK, Finset.sum_singleton]
        exact h3 q r hqI (hout r hr) (hlt q hqK).le
      · exact h4 r (hout r hr) K (hsub K hKI hqK) hKc hlt
    · by_cases hqK : q ∈ K
      · rw [hchain_q K hKI hKc hqK, Finset.sum_singleton]
        exact (h2 q hqI).2
      · exact h5 K (hsub K hKI hqK) hKc

/-- Section 3, the example after Lemma 3.2. For the chain `0 < 1`, `I = {0}` and `q = 1`, `F_B + F_R - F_S - F_T = 0`. -/
theorem sec3_chain2_difference_zero :
    ∃ s : Switch Chain2, s.I = {0} ∧ s.q = 1 ∧
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT = 0 := by
  obtain ⟨s, hI, hq, -⟩ := sec3_chain2_example
  have hmax : ∀ p : Chain2, ¬ s.q < p := by
    rw [hq]
    decide
  have hT := s.cellsT_eq_faces_of_maximal hmax
  refine ⟨s, hI, hq, ?_⟩
  rw [s.cellsR_eq_S_of_T_faces hT, hT, cellPoly_faces]
  ring

/-- Section 3, the example after Proposition 3.1. For the chain `0 < 1`, `O_{{0}}(P) = O(P)` is the triangle `0 ≤ u_0 ≤ u_1 ≤ 1`, and `O_{{0,1}}(P) = C(P)` is
the triangle `u_0 ≥ 0`, `0 ≤ u_1 ≤ 1 - u_0`. -/
theorem sec3_chain2_triangles :
    chainOrderPolytope Chain2 {0} = {u | 0 ≤ u 0 ∧ u 0 ≤ u 1 ∧ u 1 ≤ 1} ∧
    chainOrderPolytope Chain2 {0} = orderPolytope Chain2 ∧
    chainOrderPolytope Chain2 (insert 1 {0}) = {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 - u 0} ∧
    chainPolytope Chain2 = {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ 1 - u 0} := by
  obtain ⟨s, hI, hq, -, -, hO, hC⟩ := sec3_chain2_example
  rw [hI] at hO
  rw [hI, hq] at hC
  refine ⟨hO.trans Proofs.AddV170.chain2_orderPolytope_eq, hO,
    hC.trans Proofs.AddV170.chain2_chainPolytope_eq, Proofs.AddV170.chain2_chainPolytope_eq⟩

open Example21.CenterSwitch Example21.CenterGeometry in
/-- Section 3, subdivisions, the example `P = X` with `I = {a, b}` and `q = c`. The full-dimensional cells of `S` are `B ∩ {x_a ≥ x_b}` and `B ∩ {x_a ≤ x_b}`.
Those of `T` are `B ∩ {y_g ≥ y_h}` and `B ∩ {y_g ≤ y_h}`. -/
theorem sec3_X_cuts :
    center.q = XElem.c ∧
    {C | C ∈ center.cellsS ∧ adim C = Fintype.card center.P'} =
      {{u | u ∈ center.B ∧ u canonical.pb ≤ u canonical.pa},
        {u | u ∈ center.B ∧ u canonical.pa ≤ u canonical.pb}} ∧
    {C | C ∈ center.cellsT ∧ adim C = Fintype.card center.P'} =
      {{u | u ∈ center.B ∧ u canonical.ph ≤ u canonical.pg},
        {u | u ∈ center.B ∧ u canonical.pg ≤ u canonical.ph}} :=
  ⟨rfl, Proofs.AddV170.center_S_top, Proofs.AddV170.center_T_top⟩

/-- Section 3, subdivisions. Every point of a subdivided set lies in the relative interior of exactly one cell. -/
theorem sec3_subdivision_relint_partition {ι : Type*} [Fintype ι] (base : Set (ι → ℝ))
    (cells : Finset (Set (ι → ℝ))) (hsub : IsFinitePolytopalSubdivision base cells) (u : ι → ℝ) (hu : u ∈ base) :
    ∃! C, C ∈ cells ∧ u ∈ intrinsicInterior ℝ C :=
  subdivision_relint_partition base cells hsub u hu

/-- Section 3, the common refinement. `S`, `T` and `R` are finite families, and they are subdivisions of `B`. -/
theorem sec3_subdivisions {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ∃ cS cT cR : Finset (Set (s.P' → ℝ)),
      (cS : Set (Set (s.P' → ℝ))) = s.cellsS ∧ (cT : Set (Set (s.P' → ℝ))) = s.cellsT ∧
      (cR : Set (Set (s.P' → ℝ))) = s.cellsR ∧
      IsFinitePolytopalSubdivision s.B cS ∧ IsFinitePolytopalSubdivision s.B cT ∧
      IsFinitePolytopalSubdivision s.B cR :=
  Proofs.sec3_subdivisions_proved s

/-- Section 3, the maximal cells. The maximal cells of `S` are the full-dimensional sets `domL K`. They are also the cells of `S` that have the dimension of
`B`. The same holds for `T` and the sets `domU j`. -/
theorem sec3_maximal_cells_full {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (C : Set (s.P' → ℝ)) :
    ((C ∈ s.cellsS ∧ ∀ C' ∈ s.cellsS, C ⊆ C' → C' = C) ↔
      ∃ K ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' ∧ C = s.domL K) ∧
    ((C ∈ s.cellsS ∧ ∀ C' ∈ s.cellsS, C ⊆ C' → C' = C) ↔ C ∈ s.cellsS ∧ adim C = Fintype.card s.P') ∧
    ((C ∈ s.cellsT ∧ ∀ C' ∈ s.cellsT, C ⊆ C' → C' = C) ↔
      ∃ j ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' ∧ C = s.domU j) ∧
    ((C ∈ s.cellsT ∧ ∀ C' ∈ s.cellsT, C ⊆ C' → C' = C) ↔ C ∈ s.cellsT ∧ adim C = Fintype.card s.P') :=
  sec3_maximal_cells_full_proved s C

/-- Section 3, the maximal cells. `domL K` is the set of points of `B` at which the chain sum of `K` is largest. It is a polytope, and `L` equals this chain sum
on it. The same holds for `domU j` with the smallest term of `U`. -/
theorem sec3_domains_polytope_affine {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ K ∈ s.lowBranches,
      s.domL K = {u | u ∈ s.B ∧ ∀ K' ∈ s.lowBranches, s.chainSum K' u ≤ s.chainSum K u} ∧
      IsPolytope (s.domL K) ∧
      ∃ g : (s.P' → ℝ) →ᵃ[ℝ] ℝ, (∀ u, g u = s.chainSum K u) ∧ ∀ u ∈ s.domL K, s.L u = g u) ∧
    (∀ j ∈ s.upBranches,
      s.domU j = {u | u ∈ s.B ∧ ∀ j' ∈ s.upBranches, s.upVal j u ≤ s.upVal j' u} ∧
      IsPolytope (s.domU j) ∧
      ∃ g : (s.P' → ℝ) →ᵃ[ℝ] ℝ, (∀ u, g u = s.upVal j u) ∧ ∀ u ∈ s.domU j, s.U u = g u) :=
  sec3_domains_polytope_affine_proved s

/-- Section 3, the maximal cells. If `domL K` is full-dimensional and lies in `domL K'`, then `K` and `K'` have the same chain sum, and the two sets are equal.
The same holds for the sets `domU j`. -/
theorem sec3_full_domains_eq {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ K ∈ s.lowBranches, ∀ K' ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' →
      s.domL K ⊆ s.domL K' → s.chainSum K = s.chainSum K' ∧ s.domL K = s.domL K') ∧
    (∀ j ∈ s.upBranches, ∀ j' ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' →
      s.domU j ⊆ s.domU j' → s.upVal j = s.upVal j' ∧ s.domU j = s.domU j') :=
  sec3_full_domains_eq_proved s

/-- Section 3, the maximal cells. The full-dimensional sets `domL K` cover `B`, and so do the full-dimensional sets `domU j`. -/
theorem sec3_full_domains_cover {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ u ∈ s.B, ∃ K ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' ∧ u ∈ s.domL K) ∧
    (∀ u ∈ s.B, ∃ j ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' ∧ u ∈ s.domU j) :=
  sec3_full_domains_cover_proved s

/-- Section 3, restrictions and carriers. Every cell of `S`, `T` or `R` has exactly one carrier, and its relative interior lies in the relative interior of the
carrier. -/
theorem sec3_carrier {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (C : Set (s.P' → ℝ))
    (hC : C ∈ s.cellsS ∨ C ∈ s.cellsT ∨ C ∈ s.cellsR) :
    (∃! E, IsCarrier s.B E C) ∧ ∀ E, IsCarrier s.B E C → intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ E :=
  sec3_carrier_proved s C hC

/-- Section 3, restrictions and carriers. The carrier of a cell of `S`, `T` or `R` is the only face of `B` whose relative interior meets the relative interior
of the cell. -/
theorem sec3_carrier_unique {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (C : Set (s.P' → ℝ))
    (hC : C ∈ s.cellsS ∨ C ∈ s.cellsT ∨ C ∈ s.cellsR) (E : Set (s.P' → ℝ)) (hE : IsCarrier s.B E C) :
    ∀ E', IsFace s.B E' → ((intrinsicInterior ℝ E' ∩ intrinsicInterior ℝ C).Nonempty ↔ E' = E) :=
  sec3_carrier_unique_proved s C hC E hE

open HibiLi.Proofs.Cov200 in
/-- Section 3, restrictions and carriers. The carrier of a cell of `S`, `T` or `R` is the intersection of all faces of `B` that contain the cell. -/
theorem sec3_carrier_eq_sInter {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (C : Set (s.P' → ℝ))
    (hC : C ∈ s.cellsS ∨ C ∈ s.cellsT ∨ C ∈ s.cellsR) :
    IsCarrier s.B (⋂₀ {G | IsFace s.B G ∧ C ⊆ G}) C ∧ ∀ K, IsCarrier s.B K C → K = ⋂₀ {G | IsFace s.B G ∧ C ⊆ G} :=
  carrier_sInter_proved s C hC

/-- Section 3, restrictions and carriers. Let `E` be a face of `B`, and `K` one of the families `S`, `T`, `R`. A nonempty set `A ∩ E` with `A ∈ K` is a face of
`A`. The restriction `K|_E` consists of cells of `K`, and it is a finite subdivision of `E`. -/
theorem sec3_restrict_subdivision {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) {E : Set (s.P' → ℝ)}
    (hE : IsFace s.B E) (K : Set (Set (s.P' → ℝ))) (hK : K = s.cellsS ∨ K = s.cellsT ∨ K = s.cellsR) :
    (∀ A ∈ K, (A ∩ E).Nonempty → IsFace A (A ∩ E)) ∧ s.restrict K E ⊆ K ∧
      ∃ c : Finset (Set (s.P' → ℝ)), (c : Set (Set (s.P' → ℝ))) = s.restrict K E ∧
        IsFinitePolytopalSubdivision E c := by
  obtain ⟨cS, cT, cR, hS, hT, hR, subS, subT, subR⟩ := sec3_subdivisions s
  rcases hK with rfl | rfl | rfl
  · exact Proofs.AddV170.restrict_family s hE _ cS hS subS
  · exact Proofs.AddV170.restrict_family s hE _ cT hT subT
  · exact Proofs.AddV170.restrict_family s hE _ cR hR subR

/-- Lemma 3.2, the second equality. `F_B + F_R - F_S - F_T` is the sum of the local terms `δ_E` over the nonempty faces `E` of `B`. -/
theorem lemma_3_2_local {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT =
      ∑ᶠ (E : Set (s.P' → ℝ)) (_ : IsFace s.B E), s.delta E :=
  s.sum_delta_eq.symm.trans (finsum_mem_eq_finite_toFinset_sum _ s.B_isPolytope.finite_faces).symm

/-- Lemma 3.2. `F_{O_{I∪{q}}(P)} - F_{O_I(P)} = F_B + F_R - F_S - F_T`, and this is the sum of the local terms `δ_E` over the finitely many nonempty faces `E`
of `B`. -/
theorem lemma_3_2 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    {E | IsFace s.B E}.Finite ∧
    facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT ∧
    facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT =
      ∑ᶠ (E : Set (s.P' → ℝ)) (_ : IsFace s.B E), s.delta E :=
  ⟨s.B_isPolytope.finite_faces, Cited.fourier_lemma_4_1 s, lemma_3_2_local s⟩

/-- Definition 3.3, the cells in it. For a face `E` of `B` and a point `u` in its relative interior, exactly one cell of `S|_E` and exactly one cell of `T|_E`
contains `u` in its relative interior. -/
theorem def_3_3_unique_cells {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (u : s.P' → ℝ) (hu : u ∈ intrinsicInterior ℝ E) :
    (∃! A, A ∈ s.restrict s.cellsS E ∧ u ∈ intrinsicInterior ℝ A) ∧
      (∃! D, D ∈ s.restrict s.cellsT E ∧ u ∈ intrinsicInterior ℝ D) :=
  Proofs.def_3_3_unique_cells_proved s E hE u hu

/-- Section 3, the remark after Definition 3.3. `L` depends only on the coordinates `u_p` with `p < q`, and `U` only on the coordinates `u_r` with `r > q`. -/
theorem sec3_L_U_locality {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (u v : s.P' → ℝ) :
    ((∀ p : s.P', p.1 < s.q → u p = v p) → s.L u = s.L v) ∧
      ((∀ r : s.P', s.q < r.1 → u r = v r) → s.U u = s.U v) :=
  Proofs.sec3_L_U_locality_proved s u v

/-- Proposition 3.4 (Fourier, arXiv:2609.23629v1, Proposition 5.2). For every switch the subdivisions `S` and `T` are transverse relative to the faces of `B`.
-/
theorem prop_3_4 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) : s.Transverse :=
  Proofs.transverse_every_switch s

/-- Supplement to Proposition 3.4, its first case. Let `u` be a point in the relative interior of a face `E` of `B` with `L(u) = U(u)`. Then `L = U` on `E`,
both are affine on `E`, and the cells of `S|_E` and those of `T|_E` are the nonempty faces of `E`. -/
theorem sec3_transverse_equal_case {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (u : s.P' → ℝ) (hu : u ∈ intrinsicInterior ℝ E)
    (hLU : s.L u = s.U u) :
    (∀ v ∈ E, s.L v = s.U v) ∧ AffineOn s.L E ∧ AffineOn s.U E ∧
      s.restrict s.cellsS E = {C | IsFace E C} ∧ s.restrict s.cellsT E = {C | IsFace E C} :=
  Proofs.V450.transverse_equal_case_proved s E hE u hu hLU

/-- Lemma 3.5(i), first part, for a transverse switch. Let `Y` be a cell of `S` or `T` with carrier `E` and `dim Y < dim E`. Then `R(Y)` is not empty, and its
cells have carrier `E`. -/
theorem lemma_3_5_i_cover {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (Y : Set (s.P' → ℝ)) (hY : Y ∈ s.cellsS ∨ Y ∈ s.cellsT) (hYE : IsCarrier s.B E Y) (hdim : adim Y < adim E) :
    (s.RR Y).Nonempty ∧ ∀ R ∈ s.RR Y, IsCarrier s.B E R :=
  lemma_3_5_i_cover_proved s hT E hE Y hY hYE hdim

/-- Lemma 3.5(i), second part, for a transverse switch. The sets `R(Y)` and `R(Y')` are disjoint for two such cells of the same dimension: two different ones of
`S`, two different ones of `T`, or one of `S` and one of `T`. -/
theorem lemma_3_5_i_disjoint {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (Y Y' : Set (s.P' → ℝ))
    (hYY' : (Y ∈ s.cellsS ∧ Y' ∈ s.cellsS ∧ Y ≠ Y') ∨ (Y ∈ s.cellsT ∧ Y' ∈ s.cellsT ∧ Y ≠ Y') ∨
      (Y ∈ s.cellsS ∧ Y' ∈ s.cellsT))
    (hYE : IsCarrier s.B E Y) (hY'E : IsCarrier s.B E Y') (hdim : adim Y = adim Y') (hlt : adim Y < adim E) :
    Disjoint (s.RR Y) (s.RR Y') :=
  lemma_3_5_i_disjoint_proved s hT E hE Y Y' hYY' hYE hY'E hdim hlt

open HibiLi.Proofs.Cov200 in
open Filter Topology in
/-- Lemma 3.5(ii), a step of the proof. Let `A` and `B` be polytopes in `E` that have the dimension of `E`, and let `A ∩ B` be a face of `A` of dimension `dim E
- 1`. The affine hull of `A ∩ B` is a hyperplane of the affine hull of `E`. `A` and `B` lie on opposite sides of it, and neither lies in it. Near every point of
the relative interior of `A ∩ B` each of them is the whole closed half-space on its side. -/
theorem lemma_3_5_ii_opposite_sides {ι : Type*} [Fintype ι] {E A B : Set (ι → ℝ)}
    (hA : IsPolytope A) (hB : IsPolytope B) (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hAdim : adim A = adim E) (hBdim : adim B = adim E)
    (hfA : IsFace A (A ∩ B)) (hdim : adim (A ∩ B) + 1 = adim E) :
    ∃ h : (ι → ℝ) →ᵃ[ℝ] ℝ, (∀ x ∈ affineSpan ℝ E, h x = 0 ↔ x ∈ affineSpan ℝ (A ∩ B)) ∧
      (∀ x ∈ A, h x ≤ 0) ∧ (∀ x ∈ B, 0 ≤ h x) ∧ (∃ x ∈ A, h x < 0) ∧ (∃ x ∈ B, 0 < h x) ∧
      ∀ x₀ ∈ intrinsicInterior ℝ (A ∩ B), ∀ᶠ y in 𝓝 x₀, y ∈ affineSpan ℝ E →
        ((y ∈ A ↔ h y ≤ 0) ∧ (y ∈ B ↔ 0 ≤ h y)) :=
  opposite_sides_proved hA hB hAE hBE hAdim hBdim hfA hdim

/-- Lemma 3.5(ii), the pairs. Every cell `R` of `R|_E` of dimension `dim E` is the intersection of a cell of `S|_E` and a cell of `T|_E` of this dimension.
These two are the only cells of `S|_E` and `T|_E` of this dimension that contain it. -/
theorem lemma_3_5_ii_pairs {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (R : Set (s.P' → ℝ)) (hR : R ∈ s.topCells s.cellsR E) :
    ∃ S ∈ s.topCells s.cellsS E, ∃ T ∈ s.topCells s.cellsT E, R = S ∩ T ∧
      (∀ S' ∈ s.topCells s.cellsS E, R ⊆ S' → S' = S) ∧ (∀ T' ∈ s.topCells s.cellsT E, R ⊆ T' → T' = T) := by
  obtain ⟨⟨hRne, C, ⟨_, A, hA, D, hD, rfl⟩, rfl⟩, hdim⟩ := hR
  have hle : ∀ {Y Z : Set (s.P' → ℝ)}, Y ⊆ Z → adim Y ≤ adim Z := fun h =>
    Submodule.finrank_mono (vectorSpan_mono ℝ h)
  have hS : A ∩ E ∈ s.topCells s.cellsS E :=
    ⟨⟨hRne.mono fun x hx => ⟨hx.1.1, hx.2⟩, A, hA, rfl⟩,
      le_antisymm (hle Set.inter_subset_right) (hdim.symm.le.trans (hle fun x hx => ⟨hx.1.1, hx.2⟩))⟩
  have hT : D ∩ E ∈ s.topCells s.cellsT E :=
    ⟨⟨hRne.mono fun x hx => ⟨hx.1.2, hx.2⟩, D, hD, rfl⟩,
      le_antisymm (hle Set.inter_subset_right) (hdim.symm.le.trans (hle fun x hx => ⟨hx.1.2, hx.2⟩))⟩
  refine ⟨A ∩ E, hS, D ∩ E, hT, ?_, fun S' hS' hRS' => ?_, fun T' hT' hRT' => ?_⟩
  · ext x
    simp only [Set.mem_inter_iff]
    tauto
  · obtain ⟨x, hx⟩ := hRne
    refine s.topCellsS_eq_of_full_inter hE hS' hS ⟨x, hRS' hx, hx.1.1, hx.2⟩ (le_antisymm ?_ ?_)
    · exact hle (Set.inter_subset_right.trans Set.inter_subset_right)
    · exact hdim.symm.le.trans (hle fun y hy => ⟨hRS' hy, hy.1.1, hy.2⟩)
  · obtain ⟨x, hx⟩ := hRne
    refine s.topCellsT_eq_of_full_inter hE hT' hT ⟨x, hRT' hx, hx.1.2, hx.2⟩ (le_antisymm ?_ ?_)
    · exact hle (Set.inter_subset_right.trans Set.inter_subset_right)
    · exact hdim.symm.le.trans (hle fun y hy => ⟨hRT' hy, hy.1.2, hy.2⟩)

/-- Lemma 3.5(ii), for a transverse switch and every face `E` of `B`. Each cell of `R|_E` of dimension `dim E` is the intersection of a cell of `S|_E` and a
cell of `T|_E` of this dimension for exactly one such pair, the two that contain it. The bipartite graph `G_E` is connected. -/
theorem lemma_3_5_ii {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) :
    (∀ R ∈ s.topCells s.cellsR E, ∃ S ∈ s.topCells s.cellsS E, ∃ T ∈ s.topCells s.cellsT E, R = S ∩ T ∧
      (∀ S' ∈ s.topCells s.cellsS E, R ⊆ S' → S' = S) ∧ (∀ T' ∈ s.topCells s.cellsT E, R ⊆ T' → T' = T)) ∧
    (s.graphG E).Connected :=
  ⟨lemma_3_5_ii_pairs s E hE, lemma_3_5_ii_proved s hT E hE⟩

/-- Lemma 3.5(ii), a step of the proof. Let `A` and `B` be different polytopes in a polytope `E`, all three of the same dimension, and let `A ∩ B` be a face of
both, of dimension one less. Then the relative interior of `A ∩ B` lies in the relative interior of `E`. -/
theorem lemma_3_5_ii_shared_facet {ι : Type*} [Fintype ι] {E A B : Set (ι → ℝ)}
    (hE : IsPolytope E) (hA : IsPolytope A) (hB : IsPolytope B) (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hAdim : adim A = adim E) (hBdim : adim B = adim E) (hAB : A ≠ B)
    (hfA : IsFace A (A ∩ B)) (hfB : IsFace B (A ∩ B)) (hdim : adim (A ∩ B) + 1 = adim E) :
    intrinsicInterior ℝ (A ∩ B) ⊆ intrinsicInterior ℝ E :=
  interior_shared_facet hE hA hB hAE hBE hAdim hBdim hAB hfA hfB hdim

/-- Lemma 3.5(iii), for a transverse switch. All coefficients `δ_{E,k}` are nonnegative. -/
theorem lemma_3_5_iii {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (hT : s.Transverse)
    (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (k : ℕ) : 0 ≤ s.deltaCoeff E k :=
  lemma_3_5_iii_proved s hT E hE k

/-- Lemma 3.5(iii), a step of the proof. A cell of `S|_E`, `T|_E` or `R|_E` of dimension `dim E` has the carrier `E`. -/
theorem lemma_3_5_top_cells_carrier {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) :
    (∀ C ∈ s.topCells s.cellsS E, IsCarrier s.B E C) ∧ (∀ C ∈ s.topCells s.cellsT E, IsCarrier s.B E C) ∧
      (∀ C ∈ s.topCells s.cellsR E, IsCarrier s.B E C) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC => ?_⟩
  · rw [s.topCellsS_eq_carried hE] at hC
    exact hC.2.2
  · rw [s.topCellsT_eq_carried hE] at hC
    exact hC.2.2
  · rw [s.topCellsR_eq_carried hE] at hC
    exact hC.2.2

/-- Lemma 3.6, first part. The top cells of `S|_E` are the maximal convex subsets of `E` of dimension `dim E` on which `L` is affine. The same holds for `T|_E`
and `U`. -/
theorem lemma_3_6 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (A : Set (s.P' → ℝ)) :
    (A ∈ s.topCells s.cellsS E ↔ A ⊆ E ∧ Convex ℝ A ∧ adim A = adim E ∧ AffineOn s.L A ∧
      ∀ D, A ⊆ D → D ⊆ E → Convex ℝ D → AffineOn s.L D → D = A) ∧
    (A ∈ s.topCells s.cellsT E ↔ A ⊆ E ∧ Convex ℝ A ∧ adim A = adim E ∧ AffineOn s.U A ∧
      ∀ D, A ⊆ D → D ⊆ E → Convex ℝ D → AffineOn s.U D → D = A) :=
  Proofs.lemma_3_6_proved s E hE A

/-- Lemma 3.6, second part. Every convex subset of `E` of dimension `dim E` on which `L` is affine lies in a top cell of `S|_E`. The same holds for `U` and
`T|_E`. -/
theorem lemma_3_6_cover {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (D : Set (s.P' → ℝ)) (hDE : D ⊆ E) (hDc : Convex ℝ D) (hDdim : adim D = adim E) :
    (AffineOn s.L D → ∃ C ∈ s.topCells s.cellsS E, D ⊆ C) ∧
      (AffineOn s.U D → ∃ C ∈ s.topCells s.cellsT E, D ⊆ C) :=
  Proofs.lemma_3_6_cover_proved s E hE D hDE hDc hDdim

/-- Section 3, subdivisions. The full-dimensional cells of `S` are the maximal full-dimensional convex subsets of `B` on which `L` is affine. The same holds for
`T` and `U`. -/
theorem sec3_S_paper_def {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (A : Set (s.P' → ℝ)) :
    (A ∈ s.cellsS ∧ adim A = Fintype.card s.P' ↔ A ⊆ s.B ∧ Convex ℝ A ∧ adim A = Fintype.card s.P' ∧
      AffineOn s.L A ∧ ∀ D, A ⊆ D → D ⊆ s.B → Convex ℝ D → AffineOn s.L D → D = A) ∧
    (A ∈ s.cellsT ∧ adim A = Fintype.card s.P' ↔ A ⊆ s.B ∧ Convex ℝ A ∧ adim A = Fintype.card s.P' ∧
      AffineOn s.U A ∧ ∀ D, A ⊆ D → D ⊆ s.B → Convex ℝ D → AffineOn s.U D → D = A) :=
  Proofs.sec3_S_paper_def_proved s A

/-- Section 3, subdivisions, the paper's definition of `S`. The cells of `S` are the nonempty faces of the maximal full-dimensional convex subsets of `B` on
which `L` is affine. The same holds for `T` and `U`. -/
theorem sec3_S_paper_def_full {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    s.cellsS = {C | ∃ A, (A ⊆ s.B ∧ Convex ℝ A ∧ adim A = Fintype.card s.P' ∧ AffineOn s.L A ∧
        ∀ D, A ⊆ D → D ⊆ s.B → Convex ℝ D → AffineOn s.L D → D = A) ∧ IsFace A C} ∧
    s.cellsT = {C | ∃ A, (A ⊆ s.B ∧ Convex ℝ A ∧ adim A = Fintype.card s.P' ∧ AffineOn s.U A ∧
        ∀ D, A ⊆ D → D ⊆ s.B → Convex ℝ D → AffineOn s.U D → D = A) ∧ IsFace A C} :=
  Proofs.sec3_S_paper_def_full_proved s

/-- Proposition 3.7. One switch does not lower any face number: `f_k(O_I(P)) ≤ f_k(O_{I∪{q}}(P))` for every `k`. -/
theorem prop_3_7 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (k : ℕ) :
    fNum (chainOrderPolytope P s.I) k ≤ fNum (chainOrderPolytope P (insert s.q s.I)) k := by
  classical
  obtain ⟨hfin, hid₁, hid₂⟩ := lemma_3_2 s
  have hid := hid₁.trans hid₂
  have hsum : facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      ∑ E ∈ hfin.toFinset, s.delta E := by
    rw [hid]; exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hcoeff := congrArg (fun p => Polynomial.coeff p k) hsum
  simp only [coeff_sub, Proofs.facePoly_coeff, finsetSum_coeff] at hcoeff
  have hnonneg : 0 ≤ ∑ E ∈ hfin.toFinset, (s.delta E).coeff k := by
    refine Finset.sum_nonneg fun E hE => ?_
    rw [Proofs.delta_coeff]
    split_ifs
    · exact lemma_3_5_iii s (prop_3_4 s) E (hfin.mem_toFinset.mp hE) k
    · exact le_refl 0
  omega

/-- Theorem 1.2(a), Fourier's inequality `f_k(O(P)) ≤ f_k(C(P))` for every finite poset `P` and every `k`. -/
theorem fourier_thm_1_1 (P : Type u) [Fintype P] [PartialOrder P] (k : ℕ) :
    fNum (orderPolytope P) k ≤ fNum (chainPolytope P) k := by
  have h := Proofs.mono_of_step (P := P) (fun s k => prop_3_7 s k) ∅ Set.univ isLowerSet_empty isLowerSet_univ
    (Set.empty_subset _) k
  rwa [(sec3_endpoints P).1, (sec3_endpoints P).2] at h

/-! ### Section 3: further sentences and proof steps -/

/-- Proposition 3.1, a step of the proof. Every element below or above `q` lies in `I` and below `q`, or in `J` and above `q`. -/
theorem sec3_q_comparable {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ∀ p : P, (p < s.q ∨ s.q < p) → (p ∈ s.I ∧ p < s.q) ∨ (p ∉ s.I ∧ s.q < p) :=
  Proofs.sec3_q_comparable s

/-- Proposition 3.1, a step of the proof. In a chain of `I ∪ {q}` that contains `q`, all other elements lie in `I` and below `q`. -/
theorem sec3_chains_through_q {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ∀ K : Finset P, ↑K ⊆ insert s.q s.I → IsChainSet P K → s.q ∈ K → ∀ p ∈ K, p ≠ s.q → p ∈ s.I ∧ p < s.q :=
  Proofs.sec3_chains_through_q s

open Classical Filter Topology in
/-- Proposition 3.1, a step of the proof. No element of `I ∪ {q}` lies above `q`. If `K ⊆ I` is a chain of elements below `q`, then `K ∪ {q}` is a chain in `I ∪
{q}`. -/
theorem sec3_chains_through_q_converse {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ p ∈ insert s.q s.I, ¬ s.q < p) ∧
    ∀ K : Finset P, ↑K ⊆ s.I → IsChainSet P K → (∀ p ∈ K, p < s.q) →
      IsChainSet P (insert s.q K) ∧ ↑(insert s.q K) ⊆ insert s.q s.I :=
  Proofs.sec3_chains_through_q_converse s

/-- Section 3, the maximal cells. A full-dimensional convex subset of `B` on which `L` is affine lies in a full-dimensional set `domL K`. The same holds for `U`
and the sets `domU j`. -/
theorem sec3_affine_in_domain {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ D ⊆ s.B, Convex ℝ D → adim D = Fintype.card s.P' → AffineOn s.L D →
      ∃ K ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' ∧ D ⊆ s.domL K) ∧
    (∀ D ⊆ s.B, Convex ℝ D → adim D = Fintype.card s.P' → AffineOn s.U D →
      ∃ j ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' ∧ D ⊆ s.domU j) :=
  Proofs.sec3_affine_in_domain s

/-- Section 3, the common refinement. If `domL K` and `domL K'` meet, their intersection is the set of points of `domL K` at which the two chain sums agree, and
it is a face of `domL K`. The same holds for the sets `domU j`. -/
theorem sec3_domain_inter_face {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ K ∈ s.lowBranches, ∀ K' ∈ s.lowBranches, (s.domL K ∩ s.domL K').Nonempty →
      s.domL K ∩ s.domL K' = {u ∈ s.domL K | s.chainSum K u = s.chainSum K' u} ∧
        IsFace (s.domL K) (s.domL K ∩ s.domL K')) ∧
    (∀ j ∈ s.upBranches, ∀ j' ∈ s.upBranches, (s.domU j ∩ s.domU j').Nonempty →
      s.domU j ∩ s.domU j' = {u ∈ s.domU j | s.upVal j u = s.upVal j' u} ∧
        IsFace (s.domU j) (s.domU j ∩ s.domU j')) :=
  Proofs.sec3_domain_inter_face s

/-- Section 3, the common refinement. A nonempty face of a cell `A ∩ D` of `R`, with `A` in `S` and `D` in `T`, is `A₀ ∩ D₀` for a face `A₀` of `A` and a face
`D₀` of `D`. -/
theorem sec3_R_cell_faces {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ∀ A ∈ s.cellsS, ∀ D ∈ s.cellsT, ∀ F, IsFace (A ∩ D) F → ∃ A₀ D₀, IsFace A A₀ ∧ IsFace D D₀ ∧ F = A₀ ∩ D₀ :=
  Proofs.sec3_R_cell_faces s

/-- Section 3, the heuristic for Lemma 3.2. Before the switch: a face of `O_I(P)` without a segment in the direction of the coordinate `z` of `q` lies in the
graph of `L` over a cell of `S` or in the graph of `U` over a cell of `T`. Both hold exactly if `L = U` at the projection of every point of the face to `B`. -/
theorem sec3_informal_before {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (F : Set (P → ℝ))
    (hF : IsFace (chainOrderPolytope P s.I) F) (hv : ¬ HasVertical s F) :
    ((∃ C ∈ s.cellsS, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∨
     (∃ C ∈ s.cellsT, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)})) ∧
    (((∃ C ∈ s.cellsS, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∧
      (∃ C ∈ s.cellsT, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)})) ↔
      ∀ x ∈ F, s.L (fun p => x p.1) = s.U (fun p => x p.1)) :=
  Proofs.Informal.informal_before s F hF hv

/-- Section 3, the heuristic for Lemma 3.2. After the switch: a face of `O_{I∪{q}}(P)` without a segment in the direction of the coordinate `z` of `q` lies in
`{z = 0}` over a face of `B` or in the graph of `U - L` over a cell of `R`. Both hold exactly if `L = U` at the projection of every point of the face to `B`. -/
theorem sec3_informal_after {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (F : Set (P → ℝ))
    (hF : IsFace (chainOrderPolytope P (insert s.q s.I)) F) (hv : ¬ HasVertical s F) :
    ((∃ G, IsFace s.B G ∧ F ⊆ {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∨
     (∃ C ∈ s.cellsR, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧
        x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)})) ∧
    (((∃ G, IsFace s.B G ∧ F ⊆ {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∧
      (∃ C ∈ s.cellsR, F ⊆ {x | (fun p : s.P' => x p.1) ∈ C ∧
        x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)})) ↔
      ∀ x ∈ F, s.L (fun p => x p.1) = s.U (fun p => x p.1)) :=
  Proofs.Informal.informal_after s F hF hv

/-- Section 3, the heuristic for Lemma 3.2. A face of `O_I(P)` without a segment in the direction of the coordinate `z` of `q` is the graph of `L` over a cell
of `S` or the graph of `U` over a cell of `T`. -/
theorem sec3_informal_before_graph {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (F : Set (P → ℝ))
    (hF : IsFace (chainOrderPolytope P s.I) F) (hv : ¬ HasVertical s F) :
    (∃ C ∈ s.cellsS, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∨
    (∃ C ∈ s.cellsT, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)}) :=
  Proofs.V450.informal_before_graph_proved s F hF hv

/-- Section 3, the heuristic for Lemma 3.2. A face of `O_{I∪{q}}(P)` without a segment in the direction of the coordinate `z` of `q` is the part of `{z = 0}`
over a face of `B` or the graph of `U - L` over a cell of `R`. -/
theorem sec3_informal_after_graph {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (F : Set (P → ℝ))
    (hF : IsFace (chainOrderPolytope P (insert s.q s.I)) F) (hv : ¬ HasVertical s F) :
    (∃ G, IsFace s.B G ∧ F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∨
    (∃ C ∈ s.cellsR, F = {x | (fun p : s.P' => x p.1) ∈ C ∧
        x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)}) :=
  Proofs.V450.informal_after_graph_proved s F hF hv

/-- Section 3, the heuristic for Lemma 3.2. The faces of both kinds are those over the faces `G` of `B` with `L = U` on `G`. Before the switch they are the
graphs of `L` over `G`, after it the parts of `{z = 0}` over `G`. In each dimension the two polytopes have the same finite number of them. -/
theorem sec3_informal_both_kinds {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (∀ F : Set (P → ℝ), (IsFace (chainOrderPolytope P s.I) F ∧
        (∃ C ∈ s.cellsS, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∧
        (∃ C ∈ s.cellsT, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)})) ↔
      ∃ G, IsFace s.B G ∧ (∀ u ∈ G, s.L u = s.U u) ∧
        F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = s.L (fun p => x p.1)}) ∧
    (∀ F : Set (P → ℝ), (IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧
        (∃ G, IsFace s.B G ∧ F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∧
        (∃ C ∈ s.cellsR, F = {x | (fun p : s.P' => x p.1) ∈ C ∧
          x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)})) ↔
      ∃ G, IsFace s.B G ∧ (∀ u ∈ G, s.L u = s.U u) ∧
        F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∧
    ∀ k : ℕ,
      {F : Set (P → ℝ) | IsFace (chainOrderPolytope P s.I) F ∧ adim F = k ∧
        (∃ C ∈ s.cellsS, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∧
        (∃ C ∈ s.cellsT, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)})}.Finite ∧
      {F : Set (P → ℝ) | IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧ adim F = k ∧
        (∃ G, IsFace s.B G ∧ F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∧
        (∃ C ∈ s.cellsR, F = {x | (fun p : s.P' => x p.1) ∈ C ∧
          x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)})}.Finite ∧
      {F : Set (P → ℝ) | IsFace (chainOrderPolytope P s.I) F ∧ adim F = k ∧
        (∃ C ∈ s.cellsS, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.L (fun p => x p.1)}) ∧
        (∃ C ∈ s.cellsT, F = {x | (fun p : s.P' => x p.1) ∈ C ∧ x s.q = s.U (fun p => x p.1)})}.ncard =
      {F : Set (P → ℝ) | IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧ adim F = k ∧
        (∃ G, IsFace s.B G ∧ F = {x | (fun p : s.P' => x p.1) ∈ G ∧ x s.q = 0}) ∧
        (∃ C ∈ s.cellsR, F = {x | (fun p : s.P' => x p.1) ∈ C ∧
          x s.q = s.U (fun p => x p.1) - s.L (fun p => x p.1)})}.ncard :=
  Proofs.V450.informal_both_kinds_proved s

/-- Section 3, the heuristic for Lemma 3.2. In each dimension `O_I(P)` and `O_{I∪{q}}(P)` have the same number of faces that contain a segment in the direction
of the coordinate of `q`. -/
theorem sec3_informal_vertical_count {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (k : ℕ) :
    {F | IsFace (chainOrderPolytope P s.I) F ∧ adim F = k ∧ HasVertical s F}.ncard =
      {F | IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧ adim F = k ∧ HasVertical s F}.ncard :=
  Proofs.sec3_informal_vertical_count s k

open Classical Filter Topology in
/-- Section 3, the heuristic for Lemma 3.2. The coefficient of `t^k` in `F_B + F_R - F_S - F_T` is the number of `k`-faces of `O_{I∪{q}}(P)` without a segment
in the direction of the coordinate of `q`, minus the number of such faces of `O_I(P)`. -/
theorem sec3_nonvertical_coefficient {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (k : ℕ) :
    ({F | IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧ adim F = k ∧ ¬ HasVertical s F}.ncard : ℤ) -
      ({F | IsFace (chainOrderPolytope P s.I) F ∧ adim F = k ∧ ¬ HasVertical s F}.ncard : ℤ) =
        (facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT).coeff k :=
  Proofs.Fourier41.nonvertical_coefficient_proved s k

/-- Section 3, the heuristic for Lemma 3.2. The first equality of Lemma 3.2 holds if and only if in each dimension the two polytopes have the same number of
faces that contain a segment in the direction of the coordinate of `q`. -/
theorem sec3_informal_equivalence {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    (facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT) ↔
    ∀ k : ℕ, {F | IsFace (chainOrderPolytope P s.I) F ∧ adim F = k ∧ HasVertical s F}.ncard =
      {F | IsFace (chainOrderPolytope P (insert s.q s.I)) F ∧ adim F = k ∧ HasVertical s F}.ncard :=
  Proofs.Fourier41.informal_equivalence_proved s

/-- Section 3, the remark after Definition 3.3. For `p ∈ I` with `p < q < r` every point `u` of `B` satisfies `u_p ≤ u_r`. So the coordinates of `L` and those
of `U` are coupled. -/
theorem sec3_coupled_coordinates {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ∀ p r : s.P', p.1 ∈ s.I → p.1 < s.q → s.q < r.1 → ∀ u ∈ s.B, u p ≤ u r := by
  exact Proofs.sec3_coupled_coordinates s

/-- Lemma 3.5(i), a step of the proof. Let `Y` be a cell of `S` or `T`. The relative interior of every cell in `R(Y)` lies in the relative interior of `Y`. -/
theorem lemma_3_5_i_relint {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) {Y R : Set (s.P' → ℝ)} :
    (Y ∈ s.cellsS ∨ Y ∈ s.cellsT) → R ∈ s.RR Y → intrinsicInterior ℝ R ⊆ intrinsicInterior ℝ Y :=
  Proofs.lemma_3_5_i_relint s

/-- Lemma 3.5(i), a step of the proof, for a transverse switch. No cell with carrier `E` and dimension less than `dim E` is a cell of both `S` and `T`. -/
theorem lemma_3_5_i_not_both {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (hT : s.Transverse)
    (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (Y : Set (s.P' → ℝ)) (hYS : Y ∈ s.cellsS) (hYT : Y ∈ s.cellsT)
    (hYE : IsCarrier s.B E Y) (hdim : adim Y < adim E) : False :=
  Proofs.Cov1.not_both s hT E hE Y hYS hYT hYE hdim

/-- Lemma 3.5(ii), a step of the proof. The dual graph of the subdivision `R|_E` is connected. This is a lemma of Casabella, Joswig and Kastner, proved here.
The maximal cells of `R|_E` are its cells of dimension `dim E`. -/
theorem lemma_3_5_ii_dual_graph {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) :
    ∃ c : Finset (Set (s.P' → ℝ)), (c : Set (Set (s.P' → ℝ))) = s.restrict s.cellsR E ∧
      IsFinitePolytopalSubdivision E c ∧ (subdivisionDualGraph c).Connected ∧
      ∀ C ∈ c, (∀ C' ∈ c, C ⊆ C' → C' = C) ↔ adim C = adim E := by
  obtain ⟨-, -, c, hc, hsub⟩ := sec3_restrict_subdivision s hE s.cellsR (Or.inr (Or.inr rfl))
  have hEpoly : IsPolytope E := (sec3_B_dim s).1.face hE
  exact ⟨c, hc, hsub, subdivisionDualGraph_connected E c hEpoly hE.1 hsub,
    Proofs.Cov1.max_iff_full hEpoly hE.1 hsub⟩

/-- Lemma 3.5(ii), a step of the proof, for a transverse switch. Let `S ∩ T` and `S' ∩ T'` be two different cells of `R|_E` of dimension `dim E` that meet in a
common face of dimension `dim E - 1`. Then `S = S'` or `T = T'`. -/
theorem lemma_3_5_ii_adjacent_common_vertex {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (S S' T T' : Set (s.P' → ℝ))
    (hS : S ∈ s.topCells s.cellsS E) (hS' : S' ∈ s.topCells s.cellsS E)
    (hT₁ : T ∈ s.topCells s.cellsT E) (hT₂ : T' ∈ s.topCells s.cellsT E)
    (hR : S ∩ T ∈ s.topCells s.cellsR E) (hR' : S' ∩ T' ∈ s.topCells s.cellsR E) (hne : S ∩ T ≠ S' ∩ T')
    (hD : IsFace (S ∩ T) (S ∩ T ∩ (S' ∩ T')) ∧ IsFace (S' ∩ T') (S ∩ T ∩ (S' ∩ T')))
    (hdim : adim (S ∩ T ∩ (S' ∩ T')) + 1 = adim E) : S = S' ∨ T = T' :=
  Proofs.Cov1.adjacent_common_vertex s hT hE hS hS' hT₁ hT₂ hR hR' hne hD hdim

/-- Lemma 3.5(ii), a step of the proof. Every vertex of the graph `G_E` lies on an edge. -/
theorem lemma_3_5_ii_vertex_on_edge {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) :
    (∀ S ∈ s.topCells s.cellsS E, ∃ T ∈ s.topCells s.cellsT E, S ∩ T ∈ s.topCells s.cellsR E) ∧
    (∀ T ∈ s.topCells s.cellsT E, ∃ S ∈ s.topCells s.cellsS E, S ∩ T ∈ s.topCells s.cellsR E) :=
  ⟨fun _ hS => Proofs.Cov1.vertex_on_edge_S s hE hS, fun _ hT => Proofs.Cov1.vertex_on_edge_T s hE hT⟩

/-- Lemma 3.5(iii), the steps of the proof, for a transverse switch and `e = dim E`. There are no cells with carrier `E` of dimension larger than `e`. For `k <
e`, `σ_E(k) + τ_E(k) ≤ ρ_E(k)`. The cells of dimension `e` with carrier `E` in `S`, `T` and `R` are the cells of `S|_E`, `T|_E` and `R|_E` of dimension `e`. -/
theorem lemma_3_5_iii_steps {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (hT : s.Transverse) :
    (∀ k, adim E < k → s.carrierNum s.cellsS E k = 0 ∧
      s.carrierNum s.cellsT E k = 0 ∧ s.carrierNum s.cellsR E k = 0) ∧
    (∀ k, k < adim E → s.carrierNum s.cellsS E k + s.carrierNum s.cellsT E k ≤
      s.carrierNum s.cellsR E k) ∧
    {C | C ∈ s.cellsS ∧ adim C = adim E ∧ IsCarrier s.B E C} = s.topCells s.cellsS E ∧
    {C | C ∈ s.cellsT ∧ adim C = adim E ∧ IsCarrier s.B E C} = s.topCells s.cellsT E ∧
    {C | C ∈ s.cellsR ∧ adim C = adim E ∧ IsCarrier s.B E C} = s.topCells s.cellsR E := by
  exact Proofs.lemma_3_5_iii_steps s E hE hT

/-- Lemma 3.6, a step of the proof. A cell of `S|_E` of dimension `dim E` is `domL K ∩ E` for a full-dimensional set `domL K`. It is the set of points of `E` at
which `L` is the chain sum of `K`. -/
theorem lemma_3_6_cell_branch_L {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (A : Set (s.P' → ℝ)) (hA : A ∈ s.topCells s.cellsS E) :
    ∃ K ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' ∧ A = s.domL K ∩ E ∧
      A = {u ∈ E | s.L u = s.chainSum K u} := by
  exact Proofs.lemma_3_6_cell_branch_L s E hE A hA

/-- Lemma 3.6, a step of the proof. A cell of `T|_E` of dimension `dim E` is `domU j ∩ E` for a full-dimensional set `domU j`. It is the set of points of `E` at
which `U` is the term `j`. -/
theorem lemma_3_6_cell_branch_U {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (A : Set (s.P' → ℝ)) (hA : A ∈ s.topCells s.cellsT E) :
    ∃ j ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' ∧ A = s.domU j ∩ E ∧
      A = {u ∈ E | s.U u = s.upVal j u} := by
  exact Proofs.lemma_3_6_cell_branch_U s E hE A hA

/-- Lemma 3.6, a step of the proof. If `domL K ∩ E` is not empty, has the dimension of `E` and lies in `domL K' ∩ E`, then the two sets are equal. -/
theorem lemma_3_6_nested_L {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (K K' : Finset s.P') (E : Set (s.P' → ℝ)) (nonempty : (s.domL K ∩ E).Nonempty)
    (inside : s.domL K ∩ E ⊆ s.domL K' ∩ E) (dimension : adim (s.domL K ∩ E) = adim E) :
    s.domL K ∩ E = s.domL K' ∩ E := by
  exact Proofs.lemma_3_6_nested_L s K K' E nonempty inside dimension

/-- Lemma 3.6, a step of the proof. If `domU j ∩ E` is not empty, has the dimension of `E` and lies in `domU j' ∩ E`, then the two sets are equal. -/
theorem lemma_3_6_nested_U {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (j j' : Option s.P') (E : Set (s.P' → ℝ)) (nonempty : (s.domU j ∩ E).Nonempty)
    (inside : s.domU j ∩ E ⊆ s.domU j' ∩ E) (dimension : adim (s.domU j ∩ E) = adim E) :
    s.domU j ∩ E = s.domU j' ∩ E := by
  exact Proofs.lemma_3_6_nested_U s j j' E nonempty inside dimension

/-! ## Section 4 (the sharp gap) -/

/-- Lemma 4.2. If the crossing hypothesis holds at some point `w` of a face `E` of `B`, then `δ_E(t) ≥ t^(e-2)(1+t)²` coefficient by coefficient, with `e = dim
E`. -/
theorem lemma_4_2 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (w : s.P' → ℝ) (hw : CrossingAt s E w) (k : ℕ) :
    (X ^ (adim E - 2) * (1 + X) ^ 2 : ℤ[X]).coeff k ≤ (s.delta E).coeff k :=
  Proofs.lemma_4_2_of s (prop_3_4 s) (lemma_3_5_i_cover s) (lemma_3_5_i_disjoint s)
    (fun hT E hE => (lemma_3_5_ii s hT E hE).2) (lemma_3_5_iii s) (sec3_carrier s) E hE w hw k

/-- Lemma 4.2, its hypothesis with hyperplanes. In `CrossingAt` the functionals `φ` and `ψ` are linearly independent on the directions of `E`. It is the same to
say that `φ = φ(w)` and `ψ = ψ(w)` define two different hyperplanes of the affine hull of `E`. -/
theorem crossingAt_iff_v060 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (w : s.P' → ℝ) :
    CrossingAt s E w ↔
      w ∈ intrinsicInterior ℝ E ∧
      ∃ N : Set (s.P' → ℝ), Convex ℝ N ∧ N ⊆ E ∧ N ∈ nhdsWithin w E ∧
      ∃ (S₁ S₂ T₁ T₂ : Set (s.P' → ℝ)) (φ ψ : (s.P' → ℝ) →ₗ[ℝ] ℝ),
        S₁ ∈ s.topCells s.cellsS E ∧ S₂ ∈ s.topCells s.cellsS E ∧
        T₁ ∈ s.topCells s.cellsT E ∧ T₂ ∈ s.topCells s.cellsT E ∧
        (∀ A ∈ s.topCells s.cellsS E, (A ∩ N).Nonempty → A = S₁ ∨ A = S₂) ∧
        (∀ D ∈ s.topCells s.cellsT E, (D ∩ N).Nonempty → D = T₁ ∨ D = T₂) ∧
        S₁ ∩ N = {u ∈ N | φ w ≤ φ u} ∧ S₂ ∩ N = {u ∈ N | φ u ≤ φ w} ∧
        T₁ ∩ N = {u ∈ N | ψ w ≤ ψ u} ∧ T₂ ∩ N = {u ∈ N | ψ u ≤ ψ w} ∧
        φ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧ ψ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧
        {u | u ∈ affineSpan ℝ E ∧ φ u = φ w} ≠ {u | u ∈ affineSpan ℝ E ∧ ψ u = ψ w} :=
  Proofs.crossingAt_iff_v060_proved s E w

/-- Lemma 4.2, the remark in it. Its hypothesis forces `dim E ≥ 2`. -/
theorem lemma_4_2_e_ge_two {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (w : s.P' → ℝ) (hw : CrossingAt s E w) : 2 ≤ adim E := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hli⟩ := hw
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h.trans_eq Subspace.dual_finrank_eq

/-- Lemma 4.2 with its hypothesis in the form of the paper. `N ⊆ E` is a convex set that is open in the affine hull of `E` and contains `w`, and the walls lie
in two different hyperplanes. Then `e = dim E ≥ 2`, and `δ_E(t) ≥ t^(e-2)(1+t)²` coefficient by coefficient. -/
theorem lemma_4_2_v190 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (w : s.P' → ℝ) (hw : w ∈ intrinsicInterior ℝ E)
    (hN : ∃ N : Set (s.P' → ℝ), Convex ℝ N ∧ N ⊆ E ∧
      (∃ O : Set (s.P' → ℝ), IsOpen O ∧ N = O ∩ (affineSpan ℝ E : Set (s.P' → ℝ))) ∧ w ∈ N ∧
      ∃ (S₁ S₂ T₁ T₂ : Set (s.P' → ℝ)) (φ ψ : (s.P' → ℝ) →ₗ[ℝ] ℝ),
        S₁ ∈ s.topCells s.cellsS E ∧ S₂ ∈ s.topCells s.cellsS E ∧
        T₁ ∈ s.topCells s.cellsT E ∧ T₂ ∈ s.topCells s.cellsT E ∧
        (∀ A ∈ s.topCells s.cellsS E, (A ∩ N).Nonempty → A = S₁ ∨ A = S₂) ∧
        (∀ D ∈ s.topCells s.cellsT E, (D ∩ N).Nonempty → D = T₁ ∨ D = T₂) ∧
        S₁ ∩ N = {u ∈ N | φ w ≤ φ u} ∧ S₂ ∩ N = {u ∈ N | φ u ≤ φ w} ∧
        T₁ ∩ N = {u ∈ N | ψ w ≤ ψ u} ∧ T₂ ∩ N = {u ∈ N | ψ u ≤ ψ w} ∧
        φ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧ ψ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧
        {u | u ∈ affineSpan ℝ E ∧ φ u = φ w} ≠ {u | u ∈ affineSpan ℝ E ∧ ψ u = ψ w}) :
    2 ≤ adim E ∧ ∀ k : ℕ, (X ^ (adim E - 2) * (1 + X) ^ 2 : ℤ[X]).coeff k ≤ (s.delta E).coeff k := by
  obtain ⟨N, hNconv, hNE, ⟨O, hO, hNO⟩, hwN, rest⟩ := hN
  have hwO : w ∈ O := by
    rw [hNO] at hwN
    exact hwN.1
  have hnhds : N ∈ nhdsWithin w E := by
    refine mem_nhdsWithin.2 ⟨O, hO, hwO, fun u hu => ?_⟩
    rw [hNO]
    exact ⟨hu.1, subset_affineSpan ℝ E hu.2⟩
  have hcross := (crossingAt_iff_v060 s E w).2 ⟨hw, N, hNconv, hNE, hnhds, rest⟩
  exact ⟨lemma_4_2_e_ge_two s E w hcross, fun k => lemma_4_2 s E hE w hcross k⟩

/-- Section 4.2. If `a, b, c, g, h` form a copy of `X` in `P`, there is an element `q ≥ c` such that the elements above `q` do not form a chain but the elements
above any `r > q` do. -/
theorem sec4_q_exists {P : Type*} [Fintype P] [PartialOrder P] {a b c g h : P} (hX : IsXCopy a b c g h) :
    ∃ q, c ≤ q ∧ ¬ IsChain (· ≤ ·) (Set.Ioi q) ∧ ∀ r, q < r → IsChain (· ≤ ·) (Set.Ioi r) :=
  Proofs.q_exists hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.2.2.1 hX.2.2.2.2.2.2.2

/-- Section 4.2, the remark that `q = c` is not always possible. In the poset `a, b < c < d < g, h` the elements `a, b, c, g, h` form a copy of `X`. There is a
switch as in Section 4.2, and none has `q = c`. -/
theorem sec4_q_c_remark :
    IsXCopy XdElem.a XdElem.b XdElem.c XdElem.g XdElem.h ∧ Nonempty (XSwitch XdElem) ∧
      ∀ x : XSwitch XdElem, x.q ≠ XdElem.c :=
  Proofs.sec4_q_c_remark_proved

/-- Section 4.2, the reason for this remark. In the poset `a, b < c < d < g, h` the elements above `c` do not form a chain, but `c` does not have two different
upper covers. -/
theorem sec4_q_c_no_two_covers :
    ¬ IsChain (· ≤ ·) (Set.Ioi XdElem.c) ∧
      ¬ ∃ g' h' : XdElem, XdElem.c ⋖ g' ∧ XdElem.c ⋖ h' ∧ g' ≠ h' :=
  Proofs.sec4_q_c_no_two_covers_proved

/-- Section 4.2, the same example. In the poset `a, b < c < d < g, h` the element `d` is the only upper cover of `c`. -/
theorem sec4_d_only_cover_of_c : XdElem.c ⋖ XdElem.d ∧ ∀ y : XdElem, XdElem.c ⋖ y → y = XdElem.d := by
  refine ⟨?_, Proofs.R3Small.Xd_covBy_c⟩
  unfold CovBy
  simp only [lt_iff_le_not_ge]
  decide

/-- Lemma 4.3, the upper covers. Two different upper covers of an element are incomparable. -/
theorem lemma_4_3_covers_incomparable {P : Type*} [PartialOrder P] (q g' h' : P) (hg : q ⋖ g') (hh : q ⋖ h')
    (hne : g' ≠ h') : ¬ g' ≤ h' ∧ ¬ h' ≤ g' :=
  ⟨fun hle => hh.2 hg.1 (lt_of_le_of_ne hle hne), fun hle => hg.2 hh.1 (lt_of_le_of_ne hle hne.symm)⟩

/-- Lemma 4.3. For the element `q` of Section 4.2: `q` has at least two upper covers, any two different ones are incomparable, the set `I` of all elements that
are not `≥ q` is an order ideal, `q` is minimal in its complement, and `a, b ∈ I` with `a, b < q`. -/
theorem lemma_4_3 {P : Type*} [Fintype P] [PartialOrder P] {a b c g h q : P} (hX : IsXCopy a b c g h)
    (hcq : c ≤ q) (hq : ¬ IsChain (· ≤ ·) (Set.Ioi q)) (hmax : ∀ r, q < r → IsChain (· ≤ ·) (Set.Ioi r)) :
    (∃ g' h', q ⋖ g' ∧ q ⋖ h' ∧ g' ≠ h' ∧ ¬ g' ≤ h' ∧ ¬ h' ≤ g') ∧
    (∀ g' h', q ⋖ g' → q ⋖ h' → g' ≠ h' → ¬ g' ≤ h' ∧ ¬ h' ≤ g') ∧
    IsLowerSet (Set.Ici q)ᶜ ∧ (∀ p, p < q → p ∈ (Set.Ici q)ᶜ) ∧
    a ∈ (Set.Ici q)ᶜ ∧ b ∈ (Set.Ici q)ᶜ ∧ a < q ∧ b < q :=
  have h := Proofs.lemma_4_3 hX.1 hX.2.1 hcq hq hmax
  ⟨h.1, fun g' h' hg hh hne => lemma_4_3_covers_incomparable q g' h' hg hh hne, h.2⟩

/-- Section 4.2, the remark that `g'` and `h'` need not be `g` and `h`. The poset is `a, b < c < d < g', h'` with `g' < g`, and the copy of `X` is `a, b, c, g,
h'`. A switch for this copy has `q > c`, and its two upper covers are not the pair `g, h'` of the copy. The same holds for every element `q` that Section 4.2
allows for this copy. -/
theorem sec4_covers_may_differ :
    IsXCopy R3Elem.a R3Elem.b R3Elem.c R3Elem.g R3Elem.hp ∧
    (∃ x : XSwitch R3Elem, x.a = R3Elem.a ∧ x.b = R3Elem.b ∧ x.c = R3Elem.c ∧ x.g = R3Elem.g ∧
      x.h = R3Elem.hp ∧ x.c < x.q ∧ ({x.g', x.h'} : Set R3Elem) ≠ {x.g, x.h}) ∧
    ∀ q : R3Elem, R3Elem.c ≤ q → ¬ IsChain (· ≤ ·) (Set.Ioi q) →
      (∀ r, q < r → IsChain (· ≤ ·) (Set.Ioi r)) →
        R3Elem.c < q ∧ ∀ g' h' : R3Elem, q ⋖ g' → q ⋖ h' → g' ≠ h' →
          ({g', h'} : Set R3Elem) ≠ {R3Elem.g, R3Elem.hp} :=
  Proofs.sec4_covers_may_differ_proved

/-- Section 4.2, the same remark. Some poset has a switch as in Section 4.2 with `q > c` and `{g', h'} ≠ {g, h}`. -/
theorem sec4_covers_may_differ_exists :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (x : XSwitch P),
      x.c < x.q ∧ ({x.g', x.h'} : Set P) ≠ {x.g, x.h} :=
  Proofs.sec4_covers_may_differ_exists_proved

/-- Lemma 4.4. `E₀` is a face of `B` of dimension 4. It is given by the fixed values of the other coordinates and by `α, β ≥ 0`, `max(α,β) ≤ min(γ,η)` and `γ, η
≤ 1`. -/
theorem lemma_4_4 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
    (pa pb pg ph : x.toSwitch.P') (hpa : pa.1 = x.a) (hpb : pb.1 = x.b) (hpg : pg.1 = x.g')
    (hph : ph.1 = x.h') :
    IsFace x.toSwitch.B x.E0 ∧ adim x.E0 = 4 ∧
    x.E0 = {u | (∀ p : x.toSwitch.P', p.1 ∈ x.toSwitch.I → p.1 ≠ x.a → p.1 ≠ x.b → u p = 0) ∧
               (∀ r : x.toSwitch.P', r.1 ∉ x.toSwitch.I → r.1 ≠ x.g' → r.1 ≠ x.h' → u r = 1) ∧
               0 ≤ u pa ∧ 0 ≤ u pb ∧ max (u pa) (u pb) ≤ min (u pg) (u ph) ∧ u pg ≤ 1 ∧ u ph ≤ 1} :=
  Proofs.lemma_4_4_proved x pa pb pg ph hpa hpb hpg hph

open Classical in
/-- Lemma 4.4, a step of the proof. The sum of `x_p` over `p ∈ I \ {a, b}` plus the sum of `1 - y_r` over `r ∈ J' \ {g', h'}` is nonnegative on `B`. It is 0
exactly at the points with `ζ = ζ₀`. -/
theorem sec4_E0_inequality {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∀ u ∈ x.toSwitch.B,
      0 ≤ (∑ p ∈ univ.filter (fun p : x.toSwitch.P' => p.1 ∈ x.toSwitch.I ∧ p.1 ≠ x.a ∧ p.1 ≠ x.b), u p) +
        ∑ r ∈ univ.filter (fun r : x.toSwitch.P' => r.1 ∉ x.toSwitch.I ∧ r.1 ≠ x.g' ∧ r.1 ≠ x.h'), (1 - u r) ∧
      ((∑ p ∈ univ.filter (fun p : x.toSwitch.P' => p.1 ∈ x.toSwitch.I ∧ p.1 ≠ x.a ∧ p.1 ≠ x.b), u p) +
        ∑ r ∈ univ.filter (fun r : x.toSwitch.P' => r.1 ∉ x.toSwitch.I ∧ r.1 ≠ x.g' ∧ r.1 ≠ x.h'), (1 - u r) = 0 ↔
        x.zeta u = x.zeta x.u0) :=
  sec4_E0_inequality_proved x

/-- Section 4.2. On `E₀`, `L = max(α, β)` and `U = min(γ, η)`. -/
theorem sec4_E0_L_U {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∀ u ∈ x.E0, x.toSwitch.L u = max (u x.pa) (u x.pb) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph) :=
  Proofs.V450.E0_L_U_proved x

/-- Section 4.2. The coordinates `(α, β, γ, η)` map `E₀` and the base of the switch of `c` in `X` one-to-one onto the same subset of `ℝ⁴`. -/
theorem sec4_E0_copy {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    Set.InjOn (fun u : x.toSwitch.P' → ℝ => (![u x.pa, u x.pb, u x.pg, u x.ph] : Fin 4 → ℝ)) x.E0 ∧
    Set.InjOn (fun u : Example21.CenterSwitch.canonical.toSwitch.P' → ℝ =>
        (![u Example21.CenterSwitch.canonical.pa, u Example21.CenterSwitch.canonical.pb,
           u Example21.CenterSwitch.canonical.pg, u Example21.CenterSwitch.canonical.ph] : Fin 4 → ℝ))
      Example21.CenterSwitch.canonical.toSwitch.B ∧
    (fun u : x.toSwitch.P' → ℝ => (![u x.pa, u x.pb, u x.pg, u x.ph] : Fin 4 → ℝ)) '' x.E0 =
      (fun u : Example21.CenterSwitch.canonical.toSwitch.P' → ℝ =>
        (![u Example21.CenterSwitch.canonical.pa, u Example21.CenterSwitch.canonical.pb,
           u Example21.CenterSwitch.canonical.pg, u Example21.CenterSwitch.canonical.ph] : Fin 4 → ℝ))
        '' Example21.CenterSwitch.canonical.toSwitch.B :=
  Proofs.V450.E0_copy_proved x

/-- Lemma 4.5 without the set `Q_E`. There are open sets `V₄` around `(1/4,1/4,3/4,3/4)` and `V_ζ` around `ζ₀` with the following properties for `N₀ = V₄ ×
V_ζ`. (a) For every face `E ⊇ E₀` of `B`, the part `ζ` of a point of `N₀` decides whether the point lies in `E`. (b) On `B ∩ N₀`, `L = max(α + λ_a(ζ), β +
λ_b(ζ))` and `U = min(γ, η)`. The form of the paper is `lemma_4_5_paper`. -/
theorem lemma_4_5 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∃ (V4 : Set (Fin 4 → ℝ)) (Vz : Set ({p // p ∉ x.special} → ℝ)), IsOpen V4 ∧ IsOpen Vz ∧
      x.alphaPart x.u0 ∈ V4 ∧ x.zeta x.u0 ∈ Vz ∧
      (∀ E, IsFace x.toSwitch.B E → x.E0 ⊆ E → ∀ u ∈ x.N0 V4 Vz, ∀ v ∈ x.N0 V4 Vz,
        x.zeta u = x.zeta v → (u ∈ E ↔ v ∈ E)) ∧
      (∀ u ∈ x.toSwitch.B, u ∈ x.N0 V4 Vz →
        x.toSwitch.L u = max (u x.pa + x.lamA u) (u x.pb + x.lamB u) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph)) :=
  Proofs.lemma_4_5_proved x

/-- Section 4.2. `λ_a(ζ₀) = λ_b(ζ₀) = 0`. -/
theorem sec4_lam_u0 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    x.lamA x.u0 = 0 ∧ x.lamB x.u0 = 0 :=
  Proofs.sec4_lam_u0_proved x

/-- Lemma 4.5 with a section of `E` in place of `Q_E`. It is `lemma_4_5_paper` with the set `XSwitch.QE` of all `ζ` for which the point with `(α,β,γ,η) =
(1/4,1/4,3/4,3/4)` and this `ζ` lies in `E`. Near `ζ₀` this set agrees with the set `Q_E` of the paper. -/
theorem lemma_4_5_full {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∃ (V4 : Set (Fin 4 → ℝ)) (Vz : Set ({p // p ∉ x.special} → ℝ)), IsOpen V4 ∧ IsOpen Vz ∧
      x.alphaPart x.u0 ∈ V4 ∧ x.zeta x.u0 ∈ Vz ∧
      (∀ E, IsFace x.toSwitch.B E → x.E0 ⊆ E → x.zeta x.u0 ∈ x.QE E ∧ ∀ u ∈ x.N0 V4 Vz,
        (u ∈ E ↔ x.zeta u ∈ x.QE E) ∧
        (u ∈ intrinsicInterior ℝ E ↔ x.zeta u ∈ intrinsicInterior ℝ (x.QE E))) ∧
      (∀ u ∈ x.toSwitch.B, u ∈ x.N0 V4 Vz →
        x.toSwitch.L u = max (u x.pa + x.lamA u) (u x.pb + x.lamB u) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph)) :=
  Proofs.lemma_4_5_full_proved x

/-- Lemma 4.5. There are open sets `V₄` around `(1/4,1/4,3/4,3/4)` and `V_ζ` around `ζ₀` with the following properties for `N₀ = V₄ × V_ζ`. (a) For every face
`E ⊇ E₀` of `B`, `ζ₀ ∈ Q_E`, and a point of `N₀` lies in `E`, or in its relative interior, if and only if its part `ζ` lies in `Q_E`, or in its relative
interior. (b) On `B ∩ N₀`, `L = max(α + λ_a(ζ), β + λ_b(ζ))` and `U = min(γ, η)`. -/
theorem lemma_4_5_paper {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∃ (V4 : Set (Fin 4 → ℝ)) (Vz : Set ({p // p ∉ x.special} → ℝ)), IsOpen V4 ∧ IsOpen Vz ∧
      x.alphaPart x.u0 ∈ V4 ∧ x.zeta x.u0 ∈ Vz ∧
      (∀ E, IsFace x.toSwitch.B E → x.E0 ⊆ E → x.zeta x.u0 ∈ x.QEpaper E ∧ ∀ u ∈ x.N0 V4 Vz,
        (u ∈ E ↔ x.zeta u ∈ x.QEpaper E) ∧
        (u ∈ intrinsicInterior ℝ E ↔ x.zeta u ∈ intrinsicInterior ℝ (x.QEpaper E))) ∧
      (∀ u ∈ x.toSwitch.B, u ∈ x.N0 V4 Vz →
        x.toSwitch.L u = max (u x.pa + x.lamA u) (u x.pb + x.lamB u) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph)) :=
  Proofs.lemma_4_5_paper x

open Filter Topology in
/-- Lemma 4.5(a), steps of the proof, for a face `E ⊇ E₀` of `B`. `Q_E` is convex. The part `ζ` of every point of `E` lies in `Q_E`. For every neighborhood `V`
of `ζ₀` the sets `Q_E ∩ V` and `Q_E` have the same affine hull. The affine hull of `E` is the set of all points whose part `ζ` lies in the affine hull of `Q_E`.
-/
theorem sec4_E_subset_QE {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) (E : Set (x.toSwitch.P' → ℝ))
    (hE : IsFace x.toSwitch.B E) (hE0 : x.E0 ⊆ E) :
    Convex ℝ (x.QEpaper E) ∧ (∀ u ∈ E, x.zeta u ∈ x.QEpaper E) ∧
    (∀ V ∈ 𝓝 (x.zeta x.u0), affineSpan ℝ (x.QEpaper E ∩ V) = affineSpan ℝ (x.QEpaper E)) ∧
    (affineSpan ℝ E : Set (x.toSwitch.P' → ℝ)) = {u | x.zeta u ∈ affineSpan ℝ (x.QEpaper E)} :=
  ⟨Proofs.QEPaper.QEpaper_convex x E, sec4_E_subset_QE_proved x E hE hE0⟩

open HibiLi.Proofs.Cov200 in
/-- Lemma 4.5(a), a step of the proof. At `u₀` the coordinates `α, β, γ, η` lie strictly between 0 and 1. Every order inequality `y_r ≤ y_{r'}` with `r < r'`
that involves `γ` or `η` is strict, and so are all chain inequalities. -/
theorem sec4_u0_strict {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    (∀ p ∈ x.special, 0 < x.u0 p ∧ x.u0 p < 1) ∧
    (∀ r r', r ∉ x.toSwitch.I' → r' ∉ x.toSwitch.I' → r < r' → (r ∈ x.special ∨ r' ∈ x.special) →
      x.u0 r < x.u0 r') ∧
    (∀ r ∉ x.toSwitch.I', ∀ K : Finset x.toSwitch.P', ↑K ⊆ x.toSwitch.I' → IsChainSet x.toSwitch.P' K →
      (∀ p ∈ K, p < r) → ∑ p ∈ K, x.u0 p < x.u0 r) ∧
    (∀ K : Finset x.toSwitch.P', ↑K ⊆ x.toSwitch.I' → IsChainSet x.toSwitch.P' K → ∑ p ∈ K, x.u0 p < 1) :=
  u0_strict_proved x

open Classical in
/-- Section 4.2. Let `K` be a chain in the definition of `L`. If `a ∈ K`, then `b ∉ K`, and the sum of the coordinates of `K \ {a}` is a linear form in `ζ`. The
same holds with `a` and `b` exchanged. -/
theorem sec4_family_forms_zeta {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
    {K : Finset x.toSwitch.P'} (hK : K ∈ x.toSwitch.lowBranches) :
    (x.pa ∈ K → x.pb ∉ K ∧ ∃ F : ({p // p ∉ x.special} → ℝ) →ₗ[ℝ] ℝ,
      ∀ u, x.toSwitch.chainSum (K.erase x.pa) u = F (x.zeta u)) ∧
    (x.pb ∈ K → x.pa ∉ K ∧ ∃ F : ({p // p ∉ x.special} → ℝ) →ₗ[ℝ] ℝ,
      ∀ u, x.toSwitch.chainSum (K.erase x.pb) u = F (x.zeta u)) :=
  ⟨fun ha => ⟨fun hb => Proofs.Lemma46.not_both x hK ha hb,
      Proofs.AddV170.family_form_zeta_proved x hK (Or.inl rfl) ha⟩,
    fun hb => ⟨fun ha => Proofs.Lemma46.not_both x hK ha hb,
      Proofs.AddV170.family_form_zeta_proved x hK (Or.inr rfl) hb⟩⟩

open Classical in
/-- Lemma 4.5(b), with the terms that attain `L` and `U`. It is `lemma_4_5` with one more property: on `B ∩ N₀` only chains that contain `a` or `b` attain `L`,
and only `γ` or `η` attains `U`. -/
theorem lemma_4_5_strict {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∃ (V4 : Set (Fin 4 → ℝ)) (Vz : Set ({p // p ∉ x.special} → ℝ)), IsOpen V4 ∧ IsOpen Vz ∧
      x.alphaPart x.u0 ∈ V4 ∧ x.zeta x.u0 ∈ Vz ∧
      (∀ E, IsFace x.toSwitch.B E → x.E0 ⊆ E → ∀ u ∈ x.N0 V4 Vz, ∀ v ∈ x.N0 V4 Vz,
        x.zeta u = x.zeta v → (u ∈ E ↔ v ∈ E)) ∧
      (∀ u ∈ x.toSwitch.B, u ∈ x.N0 V4 Vz →
        x.toSwitch.L u = max (u x.pa + x.lamA u) (u x.pb + x.lamB u) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph)) ∧
      (∀ u ∈ x.toSwitch.B, u ∈ x.N0 V4 Vz →
        (∀ K ∈ x.toSwitch.lowBranches, x.toSwitch.chainSum K u = x.toSwitch.L u → x.pa ∈ K ∨ x.pb ∈ K) ∧
        (∀ j ∈ x.toSwitch.upBranches, x.toSwitch.upVal j u = x.toSwitch.U u → j = some x.pg ∨ j = some x.ph)) :=
  Proofs.AddV170.lemma_4_5_strict_proved x

/-- Lemma 4.6. For every face `E ⊇ E₀` of `B` the hypothesis of Lemma 4.2 holds at some point `w` of the relative interior of `E`. -/
theorem lemma_4_6 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) (E : Set (x.toSwitch.P' → ℝ))
    (hE : IsFace x.toSwitch.B E) (hE0 : x.E0 ⊆ E) : ∃ w, CrossingAt x.toSwitch E w :=
  Proofs.lemma_4_6_of_3_6 x (fun E hE A => Proofs.lemma_3_6_proved x.toSwitch E hE A) E hE hE0

/-- Lemma 4.7, the first step of the proof. A nonempty polytope `Q` has at least `binom(dim Q + 1, κ + 1)` faces of dimension `κ`, for `0 ≤ κ ≤ dim Q`. The
paper also counts the empty face, as the case `κ = -1`. -/
theorem lemma_4_7_simplex {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q) (hne : Q.Nonempty)
    (κ : ℕ) (hκ : κ ≤ adim Q) : Nat.choose (adim Q + 1) (κ + 1) ≤ fNum Q κ :=
  Proofs.lemma_4_8_simplex_proved Q hQ hne κ hκ

open HibiLi.Proofs.Cov200 in
/-- Lemma 4.7, a step of the proof. A nonempty polytope of dimension at least 1 has a facet, and for every proper face `D` it has a vertex outside `D`. -/
theorem sec4_facet_vertex_outside {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (hQ : IsPolytope Q) (hne : Q.Nonempty)
    (hs : 1 ≤ adim Q) :
    (∃ D, IsFace Q D ∧ adim D + 1 = adim Q) ∧ ∀ D, IsFace Q D → D ≠ Q → ∃ v, IsFace Q {v} ∧ v ∉ D :=
  ⟨exists_facet_proved Q hQ hne (adim Q - 1) (by omega),
    fun D hD hDQ => exists_vertex_not_mem_proved Q hQ hne D hD hDQ⟩

/-- Lemma 4.7. A nonempty face `E` of a polytope `B` lies in at least `binom(dim B - dim E, j)` faces of dimension `dim E + j`, for `0 ≤ j ≤ dim B - dim E`. -/
theorem lemma_4_7 {ι : Type*} [Fintype ι] (B : Set (ι → ℝ)) (hB : IsPolytope B) (E : Set (ι → ℝ))
    (hE : IsFace B E) (j : ℕ) (hj : j ≤ adim B - adim E) :
    Nat.choose (adim B - adim E) j ≤ {G | IsFace B G ∧ E ⊆ G ∧ adim G = adim E + j}.ncard :=
  Proofs.lemma_4_8_proved B hB E hE j hj

/-- Theorem 4.1, the main step of the proof. The switch of Section 4.2 raises the face polynomial by at least `t²(1+t)^(n-3)`, coefficient by coefficient. -/
theorem switch_step_gap {P : Type u} [Fintype P] [PartialOrder P] (x : XSwitch P) (k : ℕ) :
    (gapPoly (Fintype.card P)).coeff k ≤
      (fNum (chainOrderPolytope P (insert x.q (Set.Ici x.q)ᶜ)) k : ℤ) - fNum (chainOrderPolytope P (Set.Ici x.q)ᶜ) k := by
  classical
  let s := x.toSwitch
  -- dimensions: B is an (n−1)-polytope, E₀ a 4-face (Lemma 4.4)
  obtain ⟨hBpoly, hBdim⟩ := sec3_dim s.P' s.I' (Proofs.I'_isLowerSet s)
  obtain ⟨hE0face, hE0dim, -⟩ := lemma_4_4 x x.pa x.pb x.pg x.ph
    rfl rfl rfl rfl
  have hB : adim s.B = Fintype.card P - 1 := by rw [Switch.B, hBdim, Proofs.card_P']
  have hn5 : 5 ≤ Fintype.card P := by
    have hle : adim x.E0 ≤ adim s.B :=
      Submodule.finrank_mono (vectorSpan_mono ℝ (fun u hu => hu.1))
    rw [hE0dim, hB] at hle
    omega
  -- Lemma 3.2: the step's change is the sum of the local terms over the (finitely many) faces of B
  obtain ⟨hfin, hid₁, hid₂⟩ := lemma_3_2 s
  have hid := hid₁.trans hid₂
  let F := hfin.toFinset
  have hsum : facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      ∑ E ∈ F, s.delta E := by
    rw [hid]; exact finsum_mem_eq_finite_toFinset_sum _ hfin
  -- Section 4.4: the counting step (Lemmas 3.5(iii), 4.2, 4.6, 4.7)
  have hgapstep := Proofs.gap_from_local_terms F adim s.delta x.E0 (Fintype.card P - 5)
    (fun E hE k => by
      have hEf : IsFace s.B E := hfin.mem_toFinset.mp hE
      rw [Proofs.delta_coeff]
      split_ifs
      · exact lemma_3_5_iii s (prop_3_4 s) E hEf k
      · exact le_refl 0)
    (fun E hE hE0 k => by
      obtain ⟨w, hw⟩ := lemma_4_6 x E (hfin.mem_toFinset.mp hE) hE0
      exact lemma_4_2 s E (hfin.mem_toFinset.mp hE) w hw k)
    (fun j hj => by
      have hcount := lemma_4_7 s.B hBpoly x.E0 hE0face j (by rw [hE0dim, hB]; omega)
      rw [hE0dim, hB, show Fintype.card P - 1 - 4 = Fintype.card P - 5 by omega] at hcount
      have hset : {G | IsFace s.B G ∧ x.E0 ⊆ G ∧ adim G = 4 + j} =
          ↑(F.filter (fun E => x.E0 ⊆ E ∧ adim E = 4 + j)) := by
        ext G
        simp [F, Set.Finite.mem_toFinset]
      rw [hset, Set.ncard_coe_finset] at hcount
      exact hcount) k
  show (gapPoly (Fintype.card P)).coeff k ≤
      (fNum (chainOrderPolytope P (insert s.q s.I)) k : ℤ) - fNum (chainOrderPolytope P s.I) k
  · have hcoeff := congrArg (fun p => Polynomial.coeff p k) hsum
    simp only [coeff_sub, Proofs.facePoly_coeff] at hcoeff
    rw [hcoeff]
    have hg : gapPoly (Fintype.card P) = X ^ 2 * (1 + X) ^ (Fintype.card P - 5 + 2) := by
      unfold gapPoly; congr 2; omega
    rw [hg]
    exact hgapstep

/-- Theorem 4.1, the bound. If a poset `P` with `n` elements contains `X`, then `F_{C(P)} - F_{O(P)} ≥ t²(1+t)^(n-3)`, coefficient by coefficient. -/
theorem thm_4_1 (P : Type u) [Fintype P] [PartialOrder P] (hX : ContainsX P) (k : ℕ) :
    (gapPoly (Fintype.card P)).coeff k ≤ (fNum (chainPolytope P) k : ℤ) - fNum (orderPolytope P) k := by
  classical
  -- Section 4.2: the copy of X, the element q and its covers g', h' (Lemma 4.3), the switch of q
  obtain ⟨a, b, c, g, h, hac, hbc, hcg, hch, hab, hba, hgh, hhg⟩ := hX
  have hXc : IsXCopy a b c g h := ⟨hac, hbc, hcg, hch, hab, hba, hgh, hhg⟩
  obtain ⟨q, hcq, hq, hmax⟩ := sec4_q_exists hXc
  obtain ⟨⟨g', h', hg', hh', hne, hgh', hhg'⟩, -, -, -, -, -, haq, hbq⟩ := lemma_4_3 hXc hcq hq hmax
  let x : XSwitch P := ⟨a, b, c, g, h, hXc, q, hcq, hq, hmax, g', h', hg', hh', hne, ⟨hgh', hhg'⟩⟩
  let s := x.toSwitch
  have hstep : (gapPoly (Fintype.card P)).coeff k ≤
      (fNum (chainOrderPolytope P (insert s.q s.I)) k : ℤ) - fNum (chainOrderPolytope P s.I) k :=
    switch_step_gap x k
  -- the monotone chain O(P) = O_∅ ≤ O_I and O_{I∪{q}} ≤ O_P = C(P) (Proposition 3.7)
  have hmono : ∀ I I' : Set P, IsLowerSet I → IsLowerSet I' → I ⊆ I' →
      fNum (chainOrderPolytope P I) k ≤ fNum (chainOrderPolytope P I') k :=
    fun I I' hI hI' hII' => Proofs.mono_of_step (fun s k => prop_3_7 s k) I I' hI hI' hII' k
  have h1 := hmono ∅ s.I isLowerSet_empty s.isLowerSet (Set.empty_subset _)
  have h2 := hmono (insert s.q s.I) Set.univ (Proofs.insert_isLowerSet s) isLowerSet_univ (Set.subset_univ _)
  rw [(sec3_endpoints P).1] at h1
  rw [(sec3_endpoints P).2] at h2
  omega

/-- Section 4.4. A poset that contains `X` has at least five elements. -/
theorem sec5_contains_X_five_le (P : Type*) [Fintype P] [PartialOrder P] (hX : ContainsX P) :
    5 ≤ Fintype.card P :=
  sec5_contains_X_five_le_proved P hX

/-- Theorem 4.1 as in the abstract. If a poset `P` with `n` elements contains `X` and `2 ≤ k ≤ n-1`, then `C(P)` has at least `binom(n-3, k-2)` more faces of
dimension `k` than `O(P)`. -/
theorem thm_4_1_binom
    (P : Type u) [Fintype P] [PartialOrder P] (hX : ContainsX P) (k : ℕ) (hk2 : 2 ≤ k)
    (_hkn : k ≤ Fintype.card P - 1) :
    fNum (orderPolytope P) k + Nat.choose (Fintype.card P - 3) (k - 2) ≤ fNum (chainPolytope P) k := by
  have h := thm_4_1 P hX k
  simp only [Proofs.gapPoly_coeff, hk2, ↓reduceIte] at h
  omega

/-- Theorem 2.2, the other half, from Theorem 4.1. If `P` contains `X`, then `O(P)` and `C(P)` are not unimodularly equivalent. -/
theorem sec2_containsX_not_unimod (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (hX : ContainsX P) : ¬ UnimodEquiv (orderPolytope P) (chainPolytope P) := by
  intro h
  have h5 := sec5_contains_X_five_le P hX
  have hgap := thm_4_1_binom P hX 2 le_rfl (by omega)
  have heq := sec2_unimod_same_fvector _ _ h 2
  have hpos : 0 < Nat.choose (Fintype.card P - 3) (2 - 2) := Nat.choose_pos (by omega)
  omega

/-- Theorem 2.2 (Hibi and Li). `O(P)` and `C(P)` are unimodularly equivalent if and only if `P` does not contain `X`. That they are not equivalent if `P`
contains `X` is derived from Theorem 4.1. -/
theorem thm_2_2
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] :
    UnimodEquiv (orderPolytope P) (chainPolytope P) ↔ ¬ ContainsX P :=
  ⟨fun h hX => sec2_containsX_not_unimod P hX h, thm_2_2_no_X P⟩

section
local instance : DecidableLT XElem := decidableLTOfDecidableLE

/-- Section 1 and Theorem 1.2(c), the case `k = 1`. If `P` contains `X`, then `O(P)` and `C(P)` have the same number of edges but are not unimodularly
equivalent. `X` is such a poset, and it has more than one element. -/
theorem sec1_partb_false_k1 :
    (∀ (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P], ContainsX P →
      fNum (orderPolytope P) 1 = fNum (chainPolytope P) 1 ∧ ¬ UnimodEquiv (orderPolytope P) (chainPolytope P)) ∧
    1 < Fintype.card XElem ∧ ContainsX XElem := by
  refine ⟨fun P _ _ _ hX => ⟨sec1_edges_agree P, sec2_containsX_not_unimod P hX⟩, by decide, ?_⟩
  refine ⟨.a, .b, .c, .g, .h, ?_⟩
  decide

end

/-! ### Section 4: further sentences and proof steps -/

/-- Lemma 4.2, the steps of the proof, with its hypothesis in the form of the paper and `e = dim E`. `S₁ ∩ S₂` is a cell of `S` of dimension `e - 1` with
carrier `E`. Its relative interior contains `w`, and its affine hull is the hyperplane `φ = φ(w)`. The same holds for `T₁ ∩ T₂`, `T` and `ψ`. The intersection
of these two cells is a cell of `R` of dimension `e - 2`, and its relative interior contains `w`. It is in no `R(Y)` for a cell `Y` of `S` or `T` of dimension
`e - 2` with carrier `E`. The sets `R(S₁ ∩ S₂)` and `R(T₁ ∩ T₂)` have at least two members each. The four sets `S_i ∩ T_j` are cells of `R|_E` of dimension `e`.
-/
theorem lemma_4_2_steps {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (w : s.P' → ℝ) (hw : w ∈ intrinsicInterior ℝ E) (N S₁ S₂ T₁ T₂ : Set (s.P' → ℝ))
    (φ ψ : (s.P' → ℝ) →ₗ[ℝ] ℝ)
    (H : Convex ℝ N ∧ N ⊆ E ∧
      (∃ O : Set (s.P' → ℝ), IsOpen O ∧ N = O ∩ (affineSpan ℝ E : Set (s.P' → ℝ))) ∧ w ∈ N ∧
        S₁ ∈ s.topCells s.cellsS E ∧ S₂ ∈ s.topCells s.cellsS E ∧
        T₁ ∈ s.topCells s.cellsT E ∧ T₂ ∈ s.topCells s.cellsT E ∧
        (∀ A ∈ s.topCells s.cellsS E, (A ∩ N).Nonempty → A = S₁ ∨ A = S₂) ∧
        (∀ D ∈ s.topCells s.cellsT E, (D ∩ N).Nonempty → D = T₁ ∨ D = T₂) ∧
        S₁ ∩ N = {u ∈ N | φ w ≤ φ u} ∧ S₂ ∩ N = {u ∈ N | φ u ≤ φ w} ∧
        T₁ ∩ N = {u ∈ N | ψ w ≤ ψ u} ∧ T₂ ∩ N = {u ∈ N | ψ u ≤ ψ w} ∧
        φ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧ ψ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧
        {u | u ∈ affineSpan ℝ E ∧ φ u = φ w} ≠ {u | u ∈ affineSpan ℝ E ∧ ψ u = ψ w}) :
    S₁ ∩ S₂ ∈ s.cellsS ∧ adim (S₁ ∩ S₂) + 1 = adim E ∧ w ∈ intrinsicInterior ℝ (S₁ ∩ S₂) ∧
      IsCarrier s.B E (S₁ ∩ S₂) ∧
      (affineSpan ℝ (S₁ ∩ S₂) : Set _) = {u | u ∈ affineSpan ℝ E ∧ φ u = φ w} ∧
    T₁ ∩ T₂ ∈ s.cellsT ∧ adim (T₁ ∩ T₂) + 1 = adim E ∧ w ∈ intrinsicInterior ℝ (T₁ ∩ T₂) ∧
      IsCarrier s.B E (T₁ ∩ T₂) ∧
      (affineSpan ℝ (T₁ ∩ T₂) : Set _) = {u | u ∈ affineSpan ℝ E ∧ ψ u = ψ w} ∧
    (S₁ ∩ S₂) ∩ (T₁ ∩ T₂) ∈ s.cellsR ∧ adim ((S₁ ∩ S₂) ∩ (T₁ ∩ T₂)) + 2 = adim E ∧
      w ∈ intrinsicInterior ℝ ((S₁ ∩ S₂) ∩ (T₁ ∩ T₂)) ∧
      (∀ Y, (Y ∈ s.cellsS ∨ Y ∈ s.cellsT) → IsCarrier s.B E Y → adim Y + 2 = adim E →
        (S₁ ∩ S₂) ∩ (T₁ ∩ T₂) ∉ s.RR Y) ∧
    2 ≤ (s.RR (S₁ ∩ S₂)).ncard ∧ 2 ≤ (s.RR (T₁ ∩ T₂)).ncard ∧
    S₁ ∩ T₁ ∈ s.topCells s.cellsR E ∧ S₁ ∩ T₂ ∈ s.topCells s.cellsR E ∧
    S₂ ∩ T₁ ∈ s.topCells s.cellsR E ∧ S₂ ∩ T₂ ∈ s.topCells s.cellsR E :=
  Proofs.lemma_4_2_steps_proved s E hE w hw N S₁ S₂ T₁ T₂ φ ψ H

/-- Lemma 4.3, a step of the proof. If `q < r`, then `q` has an upper cover that is `≤ r`. -/
theorem sec4_upper_cover_below {P : Type*} [Fintype P] [PartialOrder P] (q r : P) (h : q < r) :
    ∃ s', q ⋖ s' ∧ s' ≤ r := by
  exact Proofs.sec4_upper_cover_below q r h

/-- Section 4.2. For the switch of this section every `r ∈ J \ {q}` satisfies `r > q`. -/
theorem sec4_remaining_above_q {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∀ r : x.toSwitch.P', r.1 ∉ x.toSwitch.I → x.q < r.1 := by
  exact Proofs.sec4_remaining_above_q x

/-- Lemmas 4.4 and 4.5, a step of the proofs. No element of `J \ {q}` lies below `g'` or below `h'`. -/
theorem sec4_no_remaining_below_covers {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∀ r : P, r ∉ x.toSwitch.I → r ≠ x.q → ¬ r < x.g' ∧ ¬ r < x.h' := by
  exact Proofs.sec4_no_remaining_below_covers x

/-- Lemma 4.6 with the hypothesis of Lemma 4.2 in the form of the paper. For every face `E ⊇ E₀` of `B` there are a point `w` in the relative interior of `E`, a
convex set `N ⊆ E` that is open in the affine hull of `E` and contains `w`, cells `S₁, S₂, T₁, T₂` and two different hyperplanes, as in `lemma_4_2_v190`. -/
theorem lemma_4_6_v190 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) (E : Set (x.toSwitch.P' → ℝ))
    (hE : IsFace x.toSwitch.B E) (hE0 : x.E0 ⊆ E) :
    ∃ w ∈ intrinsicInterior ℝ E, ∃ N : Set (x.toSwitch.P' → ℝ), Convex ℝ N ∧ N ⊆ E ∧
      (∃ O : Set (x.toSwitch.P' → ℝ), IsOpen O ∧ N = O ∩ (affineSpan ℝ E : Set (x.toSwitch.P' → ℝ))) ∧ w ∈ N ∧
      ∃ (S₁ S₂ T₁ T₂ : Set (x.toSwitch.P' → ℝ)) (φ ψ : (x.toSwitch.P' → ℝ) →ₗ[ℝ] ℝ),
        S₁ ∈ x.toSwitch.topCells x.toSwitch.cellsS E ∧ S₂ ∈ x.toSwitch.topCells x.toSwitch.cellsS E ∧
        T₁ ∈ x.toSwitch.topCells x.toSwitch.cellsT E ∧ T₂ ∈ x.toSwitch.topCells x.toSwitch.cellsT E ∧
        (∀ A ∈ x.toSwitch.topCells x.toSwitch.cellsS E, (A ∩ N).Nonempty → A = S₁ ∨ A = S₂) ∧
        (∀ D ∈ x.toSwitch.topCells x.toSwitch.cellsT E, (D ∩ N).Nonempty → D = T₁ ∨ D = T₂) ∧
        S₁ ∩ N = {u ∈ N | φ w ≤ φ u} ∧ S₂ ∩ N = {u ∈ N | φ u ≤ φ w} ∧
        T₁ ∩ N = {u ∈ N | ψ w ≤ ψ u} ∧ T₂ ∩ N = {u ∈ N | ψ u ≤ ψ w} ∧
        φ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧ ψ.domRestrict (vectorSpan ℝ E) ≠ 0 ∧
        {u | u ∈ affineSpan ℝ E ∧ φ u = φ w} ≠ {u | u ∈ affineSpan ℝ E ∧ ψ u = ψ w} :=
  Proofs.Cov1.lemma_4_6_v190_proved x E hE hE0

open Classical Filter Topology in
/-- Lemma 4.6, the point `w` of the proof. Every face `E ⊇ E₀` of `B` has a point `w` in its relative interior with `α + λ_a = β + λ_b` and `γ = η`. `E`
contains segments around `w` in the directions of `α` and of `γ`. Near `w` in `E`, `λ_a` and `λ_b` are linear in `ζ`, and each is the sum of one chain of its
family. The two terms of `L` with these chains are different functions on the affine hull of `E`. -/
theorem lemma_4_6_point {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
    (E : Set (x.toSwitch.P' → ℝ)) (hE : IsFace x.toSwitch.B E) (hE0 : x.E0 ⊆ E) :
    ∃ w ∈ intrinsicInterior ℝ E,
      w x.pa + x.lamA w = w x.pb + x.lamB w ∧ w x.pg = w x.ph ∧
      (∃ ε > 0, ∀ t : ℝ, |t| < ε → w + t • Pi.single x.pa 1 ∈ E ∧ w + t • Pi.single x.pg 1 ∈ E) ∧
      (∃ μa μb : ({p // p ∉ x.special} → ℝ) →ₗ[ℝ] ℝ,
        ∀ᶠ u in 𝓝[E] w, x.lamA u = μa (x.zeta u) ∧ x.lamB u = μb (x.zeta u)) ∧
      ∃ Ka ∈ x.toSwitch.lowBranches, x.pa ∈ Ka ∧
        ∃ Kb ∈ x.toSwitch.lowBranches, x.pb ∈ Kb ∧
          (∀ᶠ u in 𝓝[E] w, x.lamA u = x.toSwitch.chainSum (Ka.erase x.pa) u ∧
            x.lamB u = x.toSwitch.chainSum (Kb.erase x.pb) u) ∧
          (∃ u ∈ affineSpan ℝ E,
            u x.pa + x.toSwitch.chainSum (Ka.erase x.pa) u ≠
              u x.pb + x.toSwitch.chainSum (Kb.erase x.pb) u) :=
  Proofs.lemma_4_6_point_full x E hE hE0

/-- Lemma 4.6, a step of the proof. At a point with `α = 1/4 + (λ_b - λ_a)/2`, `β = 1/4 - (λ_b - λ_a)/2` and `γ = η = 3/4` the two terms of the maximum in Lemma
4.5(b) are both `1/4 + (λ_a + λ_b)/2`, and the two terms of the minimum are both `3/4`. -/
theorem lemma_4_6_point_values {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
    (w : x.toSwitch.P' → ℝ) (hα : w x.pa = 1 / 4 + (x.lamB w - x.lamA w) / 2)
    (hβ : w x.pb = 1 / 4 - (x.lamB w - x.lamA w) / 2) (hγ : w x.pg = 3 / 4) (hη : w x.ph = 3 / 4) :
    w x.pa + x.lamA w = 1 / 4 + (x.lamA w + x.lamB w) / 2 ∧
      w x.pb + x.lamB w = 1 / 4 + (x.lamA w + x.lamB w) / 2 ∧
      w x.pg = 3 / 4 ∧ w x.ph = 3 / 4 :=
  Proofs.V450.lemma_4_6_point_values_proved x w hα hβ hγ hη

open Classical Filter Topology in
/-- Lemma 4.7, a step of the proof. Let `D` be a facet and `v` a vertex of the polytope `Q`, and `s = dim Q`. At least `binom(s, κ+1)` of the faces of dimension
`κ` lie in `D`, and at least `binom(s, κ)` of them contain `v`. -/
theorem lemma_4_7_facet_counts {ι : Type*} [Fintype ι] (Q D : Set (ι → ℝ))
    (hQ : IsPolytope Q) (hD : IsFace Q D) (facet : adim D + 1 = adim Q)
    (v : ι → ℝ) (hv : IsFace Q {v}) (κ : ℕ) :
    Nat.choose (adim Q) (κ + 1) ≤ {F | IsFace Q F ∧ adim F = κ ∧ F ⊆ D}.ncard ∧
    Nat.choose (adim Q) κ ≤ {F | IsFace Q F ∧ adim F = κ ∧ v ∈ F}.ncard :=
  Proofs.lemma_4_7_facet_counts_all Q D hQ hD facet v hv κ

/-- Lemma 4.7, a step of the proof. If `v ∉ D`, then no face lies in `D` and contains `v`. -/
theorem sec4_facet_families_disjoint {ι : Type*} [Fintype ι] (Q D : Set (ι → ℝ))
    (v : ι → ℝ) (outside : v ∉ D) (κ : ℕ) :
    Disjoint {F | IsFace Q F ∧ adim F = κ ∧ F ⊆ D} {F | IsFace Q F ∧ adim F = κ ∧ v ∈ F} := by
  exact Proofs.sec4_facet_families_disjoint Q D v outside κ

/-- Section 4.4, the displayed identity. For `n ≥ 5` the sum of `binom(n-5, e-4) t^(e-2) (1+t)²` over `4 ≤ e ≤ n-1` is `t²(1+t)^(n-3)`. -/
theorem sec4_sum_identity (n : ℕ) (hn : 5 ≤ n) :
    ∑ e ∈ Finset.Icc 4 (n - 1), (Nat.choose (n - 5) (e - 4) : ℤ[X]) * (X ^ (e - 2) * (1 + X) ^ 2) =
      X ^ 2 * (1 + X) ^ (n - 3) :=
  Proofs.Cov1.sum_identity n hn

/-- Section 4.4. Let `p_1, …, p_n` be a linear extension of `P`. For `j < n` the set `I_j = {p_1, …, p_j}` is an order ideal, and `p_{j+1}` is a minimal element
of its complement. In Lean `e i` is `p_{i+1}`. -/
theorem sec4_linext_prefixes (P : Type*) [Fintype P] [PartialOrder P] (e : Fin (Fintype.card P) ≃ P)
    (he : ∀ i j, e i < e j → i < j) (j : ℕ) (hj : j < Fintype.card P) :
    IsLowerSet {p | (e.symm p : ℕ) < j} ∧ e ⟨j, hj⟩ ∉ {p | (e.symm p : ℕ) < j} ∧
      ∀ p, p < e ⟨j, hj⟩ → (e.symm p : ℕ) < j :=
  Proofs.sec4_linext_prefixes P e he j hj

open Classical Filter Topology in
/-- Section 4.4. Every set `I_j` of a linear extension is an order ideal, also `I_n = P`. -/
theorem sec4_linext_prefix_isLowerSet {P : Type*} [Fintype P] [PartialOrder P]
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j, e i < e j → i < j) (j : ℕ) :
    IsLowerSet {p | (e.symm p : ℕ) < j} :=
  Proofs.sec4_linext_prefix_isLowerSet e he j

/-- Section 4.4. For the switch of Section 4.2 some linear extension of `P` lists first the elements of `I` and then `q`. -/
theorem sec4_linext_through_switch {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) :
    ∃ (e : Fin (Fintype.card P) ≃ P) (j₀ : ℕ) (hj₀ : j₀ < Fintype.card P), (∀ i j, e i < e j → i < j) ∧
      {p | (e.symm p : ℕ) < j₀} = x.toSwitch.I ∧ e ⟨j₀, hj₀⟩ = x.q :=
  Proofs.sec4_linext_through_switch x

/-! ## Section 5 (sharpness and the equality part) -/

open Classical Filter Topology in
/-- Section 4.4. A linear extension of `I`, then `q`, then a linear extension of the other elements is a linear extension of `P`. -/
theorem sec4_linext_concat {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (e : Fin (Fintype.card P) ≃ P)
    (hI : ∀ i, e i ∈ s.I ↔ (i : ℕ) < s.I.ncard)
    (hq : (e.symm s.q : ℕ) = s.I.ncard)
    (heI : ∀ i j, e i ∈ s.I → e j ∈ s.I → e i < e j → i < j)
    (heJ : ∀ i j, e i ∉ s.I → e j ∉ s.I → e i ≠ s.q → e j ≠ s.q → e i < e j → i < j) :
    ∀ i j, e i < e j → i < j :=
  Proofs.sec4_linext_concat s e hI hq heI heJ

/-- Proposition 5.1. `F_{C(X)} - F_{O(X)} = t² + 2t³ + t⁴`. -/
theorem prop_5_1 :
    facePoly (chainPolytope XElem) - facePoly (orderPolytope XElem) = X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  ext k
  rw [coeff_sub, Proofs.facePoly_coeff, Proofs.facePoly_coeff, (ex_2_1 k).1, (ex_2_1 k).2]
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [coeff_X_pow]

/-- Proposition 5.1, a step of the proof. At a switch of `a` or `b` in `X`, `L = 0` on `B`. At a switch of `g` or `h`, `U = 1` on `B`. Every switch of an
element other than `c` leaves the face polynomial unchanged. -/
theorem prop_5_1_other_switches (s : Switch XElem) :
    ((s.q = XElem.a ∨ s.q = XElem.b) → ∀ u ∈ s.B, s.L u = 0) ∧
    ((s.q = XElem.g ∨ s.q = XElem.h) → ∀ u ∈ s.B, s.U u = 1) ∧
    (s.q ≠ XElem.c → facePoly (chainOrderPolytope XElem (insert s.q s.I)) = facePoly (chainOrderPolytope XElem s.I)) :=
  prop_5_1_other_switches_of s (Cited.fourier_lemma_4_1 s)

/-- Proposition 5.1, a step of the proof, for every poset. If no element of `I` lies below `q`, then `L = 0`, the cells of `S` are the nonempty faces of `B`,
and `R = T`. If no element lies above `q`, then `U = 1`, the cells of `T` are the nonempty faces of `B`, and `R = S`. In both cases the face polynomial does not
change. For the chain `0 < 1` and the switch of `0` from `I = ∅` the new polytope is `O(P)`. -/
theorem sec5_minimal_switch_faces {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    ((∀ p ∈ s.I, ¬ p < s.q) →
      (∀ u, s.L u = 0) ∧ AffineOn s.L s.B ∧ s.cellsS = {C | IsFace s.B C} ∧ cellPoly s.cellsS = facePoly s.B ∧
      s.cellsR = s.cellsT ∧ facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT = 0 ∧
      facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) = 0) ∧
    ((∀ p : P, ¬ s.q < p) →
      (∀ u, s.U u = 1) ∧ AffineOn s.U s.B ∧ s.cellsT = {C | IsFace s.B C} ∧ cellPoly s.cellsT = facePoly s.B ∧
      s.cellsR = s.cellsS ∧ facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT = 0 ∧
      facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) = 0) ∧
    (∀ s' : Switch Chain2, s'.I = ∅ → s'.q = 0 →
      (∀ u, s'.L u = 0) ∧ chainOrderPolytope Chain2 (insert s'.q s'.I) = orderPolytope Chain2) :=
  by
    obtain ⟨ha, hb, hc⟩ := sec5_minimal_switch_faces_proved s
    refine ⟨fun h => ?_, fun h => ?_, hc⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha h
      exact ⟨h1, h2, h3, h4, h5, h6, (Cited.fourier_lemma_4_1 s).trans h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb h
      exact ⟨h1, h2, h3, h4, h5, h6, (Cited.fourier_lemma_4_1 s).trans h6⟩

/-- Proposition 5.1, the switch of `c`. `X` has a switch as in Section 4.2, and every such switch has `q = c` and `E₀ = B`. The local term of every proper face
is 0. With carrier `B`, `S` and `T` each have two cells of dimension 4 and one of dimension 3, and `R` has four of dimension 4, four of dimension 3 and one of
dimension 2. So `δ_B = t² + 2t³ + t⁴`. -/
theorem prop_5_1_c_switch :
    Nonempty (XSwitch XElem) ∧ ∀ x : XSwitch XElem, x.q = XElem.c ∧ x.E0 = x.toSwitch.B ∧
      (∀ E, IsFace x.toSwitch.B E → E ≠ x.toSwitch.B → x.toSwitch.delta E = 0) ∧
      (∀ k, x.toSwitch.carrierNum x.toSwitch.cellsS x.toSwitch.B k = if k = 4 then 2 else if k = 3 then 1 else 0) ∧
      (∀ k, x.toSwitch.carrierNum x.toSwitch.cellsT x.toSwitch.B k = if k = 4 then 2 else if k = 3 then 1 else 0) ∧
      (∀ k, x.toSwitch.carrierNum x.toSwitch.cellsR x.toSwitch.B k =
        if k = 4 then 4 else if k = 3 then 4 else if k = 2 then 1 else 0) ∧
      x.toSwitch.delta x.toSwitch.B = X ^ 2 + 2 * X ^ 3 + X ^ 4 :=
  prop_5_1_c_switch_proved

open Example21 in
/-- Proposition 5.1, the switch of `c`. `L = max(0, α, β)` and `U = min(γ, η, 1)`. The set for the empty chain is `B ∩ {α = β = 0}`, and the set for the
constant 1 is `B ∩ {γ = η = 1}`. Neither is full-dimensional. -/
theorem sec5_center_A0_A1 :
    let s := CenterResult.center
    let α : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pa
    let β : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pb
    let γ : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pg
    let η : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.ph
    (∀ u, s.L u = max 0 (max (α u) (β u))) ∧
    s.domL ∅ = {u | u ∈ s.B ∧ α u = 0 ∧ β u = 0} ∧ adim (s.domL ∅) ≠ Fintype.card s.P' ∧
    (∀ u, s.U u = min (min (γ u) (η u)) 1) ∧
    s.domU none = {u | u ∈ s.B ∧ γ u = 1 ∧ η u = 1} ∧ adim (s.domU none) ≠ Fintype.card s.P' := by
  intro s α β γ η
  exact sec5_center_A0_A1_proved

open HibiLi.Proofs.Cov200 in
/-- Proposition 5.1, a step of the proof. If the intersection of a cell of `S` and a cell of `T` has the carrier `B`, then both cells have the carrier `B`. -/
theorem sec5_RT_carrier {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) {S T : Set (s.P' → ℝ)}
    (hS : S ∈ s.cellsS) (hT : T ∈ s.cellsT) (h : IsCarrier s.B s.B (S ∩ T)) :
    IsCarrier s.B s.B S ∧ IsCarrier s.B s.B T :=
  RT_carrier_proved s hS hT h

open HibiLi.Proofs.Cov200 in
open HibiLi.Example21 HibiLi.Example21.CenterGeometry in
/-- Figure 3, inside its slice `α + β = 1/2`, `γ + η = 3/2` of `B`. `L` is not affine on any neighborhood of a point with `α = β`, and `U` is not affine on any
neighborhood of a point with `γ = η`. -/
theorem fig2_L_not_affine_near :
    (∀ v : Coord → ℝ, v ∈ center.B → v CenterSwitch.canonical.pa + v CenterSwitch.canonical.pb = 1 / 2 →
      v CenterSwitch.canonical.pg + v CenterSwitch.canonical.ph = 3 / 2 →
      v CenterSwitch.canonical.pa = v CenterSwitch.canonical.pb → ∀ ε > 0,
      ¬ AffineOn center.L {u | u ∈ center.B ∧ u CenterSwitch.canonical.pa + u CenterSwitch.canonical.pb = 1 / 2 ∧
        u CenterSwitch.canonical.pg + u CenterSwitch.canonical.ph = 3 / 2 ∧ dist u v < ε}) ∧
    (∀ v : Coord → ℝ, v ∈ center.B → v CenterSwitch.canonical.pa + v CenterSwitch.canonical.pb = 1 / 2 →
      v CenterSwitch.canonical.pg + v CenterSwitch.canonical.ph = 3 / 2 →
      v CenterSwitch.canonical.pg = v CenterSwitch.canonical.ph → ∀ ε > 0,
      ¬ AffineOn center.U {u | u ∈ center.B ∧ u CenterSwitch.canonical.pa + u CenterSwitch.canonical.pb = 1 / 2 ∧
        u CenterSwitch.canonical.pg + u CenterSwitch.canonical.ph = 3 / 2 ∧ dist u v < ε}) :=
  ⟨fun v hv ha hg hξ _ hε => L_not_affine_near_proved v hv ha hg hξ hε,
    fun v hv ha hg hω _ hε => U_not_affine_near_proved v hv ha hg hω hε⟩

open HibiLi.Proofs.Fig2B in
open HibiLi.Example21 HibiLi.Example21.CenterGeometry in
/-- Figure 3. `L` is not affine on any neighborhood in `B` of a point with `α = β`, and `U` is not affine on any neighborhood in `B` of a point with `γ = η`. -/
theorem fig2_not_affine_near_B :
    (∀ v ∈ center.B, v CenterSwitch.canonical.pa = v CenterSwitch.canonical.pb → ∀ ε > 0,
      ¬ AffineOn center.L {u | u ∈ center.B ∧ dist u v < ε}) ∧
    (∀ v ∈ center.B, v CenterSwitch.canonical.pg = v CenterSwitch.canonical.ph → ∀ ε > 0,
      ¬ AffineOn center.U {u | u ∈ center.B ∧ dist u v < ε}) :=
  ⟨fun v hv hξ _ hε => L_not_affine_near_B_proved v hv hξ hε,
    fun v hv hω _ hε => U_not_affine_near_B_proved v hv hω hε⟩

/-- Proposition 5.1, a step of the proof, for every switch. If `L` is affine on a face `E` of `B`, then `E` is a cell of `S` and the only one with carrier `E`,
the cells of `S|_E` are the nonempty faces of `E`, `R|_E = T|_E`, and all `δ_{E,k}` are 0. The same holds for `U` with `S` and `T` exchanged. -/
theorem sec5_affine_face {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) :
    (AffineOn s.L E → E ∈ s.cellsS ∧
      s.restrict s.cellsS E = {C | IsFace E C} ∧
      (∀ C ∈ s.cellsS, IsCarrier s.B E C → C = E) ∧
      s.restrict s.cellsR E = s.restrict s.cellsT E ∧
      ∀ k, s.deltaCoeff E k = 0) ∧
    (AffineOn s.U E → E ∈ s.cellsT ∧
      s.restrict s.cellsT E = {C | IsFace E C} ∧
      (∀ C ∈ s.cellsT, IsCarrier s.B E C → C = E) ∧
      s.restrict s.cellsR E = s.restrict s.cellsS E ∧
      ∀ k, s.deltaCoeff E k = 0) := by
  refine ⟨fun hL => ?_, fun hU => ?_⟩
  · have hES := B3.mem_cellsS_of_affineOn s hE hL
    exact ⟨hES, B3.restrict_cellsS_eq_faces s hES, fun C hC hcar => B3.carrier_eq_of_cellsS s hE hES hC hcar,
      B3.restrict_cellsR_eq_T s hE hES, fun k => B3.deltaCoeff_eq_zero_of_S s hE hES k⟩
  · have hET := B3.mem_cellsT_of_affineOn s hE hU
    exact ⟨hET, B3.restrict_cellsT_eq_faces s hET, fun C hC hcar => B3.carrier_eq_of_cellsT s hE hET hC hcar,
      B3.restrict_cellsR_eq_S s hE hET, fun k => B3.deltaCoeff_eq_zero_of_T s hE hET k⟩

open Example21 in
/-- Proposition 5.1, a step of the proof, for the switch of `c`. Every proper face of `B` lies in one of the hyperplanes `α = 0`, `β = 0`, `γ = 1`, `η = 1`, `α
= γ`, `α = η`, `β = γ`, `β = η`. In `B`, `L` is affine on the first two and `U` on the next two. On the last four `L = U`, and both are affine. So `L` or `U` is
affine on every proper face. -/
theorem prop_5_1_proper_faces_affine :
    let s := CenterResult.center
    let α : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pa
    let β : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pb
    let γ : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.pg
    let η : (s.P' → ℝ) → ℝ := fun u => u CenterSwitch.canonical.ph
    (∀ E, IsFace s.B E → E ≠ s.B →
      E ⊆ {u | α u = 0} ∨ E ⊆ {u | β u = 0} ∨ E ⊆ {u | γ u = 1} ∨ E ⊆ {u | η u = 1} ∨
      E ⊆ {u | α u = γ u} ∨ E ⊆ {u | α u = η u} ∨ E ⊆ {u | β u = γ u} ∨ E ⊆ {u | β u = η u}) ∧
    AffineOn s.L {u | u ∈ s.B ∧ α u = 0} ∧ AffineOn s.L {u | u ∈ s.B ∧ β u = 0} ∧
    AffineOn s.U {u | u ∈ s.B ∧ γ u = 1} ∧ AffineOn s.U {u | u ∈ s.B ∧ η u = 1} ∧
    (∀ u ∈ s.B, (α u = γ u ∨ α u = η u ∨ β u = γ u ∨ β u = η u) → s.L u = s.U u) ∧
    (AffineOn s.L {u | u ∈ s.B ∧ α u = γ u} ∧ AffineOn s.U {u | u ∈ s.B ∧ α u = γ u}) ∧
    (AffineOn s.L {u | u ∈ s.B ∧ α u = η u} ∧ AffineOn s.U {u | u ∈ s.B ∧ α u = η u}) ∧
    (AffineOn s.L {u | u ∈ s.B ∧ β u = γ u} ∧ AffineOn s.U {u | u ∈ s.B ∧ β u = γ u}) ∧
    (AffineOn s.L {u | u ∈ s.B ∧ β u = η u} ∧ AffineOn s.U {u | u ∈ s.B ∧ β u = η u}) ∧
    (∀ E, IsFace s.B E → E ≠ s.B → AffineOn s.L E ∨ AffineOn s.U E) := by
  intro s α β γ η
  exact ⟨fun _ hE hne => B2.proper_face_hyperplane hE hne, B2.L_alpha, B2.L_beta, B2.U_gamma, B2.U_eta,
    fun _ hu h => B2.L_eq_U hu h, B2.LU_alpha_gamma, B2.LU_alpha_eta, B2.LU_beta_gamma, B2.LU_beta_eta,
    fun _ hE hne => B2.proper_face_affine hE hne⟩

open Example21 Example21.CenterRegions Example21.NamedCells Example21.CenterGeometry in
/-- Proposition 5.1, the cells with carrier `B` for the switch of `c`, each by name, in the coordinates `(α, β, γ, η)`. In `S` they are the two halves of `B`
with `α ≤ β` and `α ≥ β` and the wall `α = β`. In `T` they are the same with `γ` and `η`. In `R` they are the four intersections of the halves, the four halves
of the walls, and `B ∩ {α = β, γ = η}`. They have the dimensions 4, 3 and 2. -/
theorem prop_5_1_cells_with_carrier_B :
    (fun C => canonicalEquiv '' C) '' {C | C ∈ center.cellsS ∧ IsCarrier center.B center.B C} =
      {body (some false) none, body (some true) none, wallS} ∧
    (fun C => canonicalEquiv '' C) '' {C | C ∈ center.cellsT ∧ IsCarrier center.B center.B C} =
      {body none (some false), body none (some true), wallT} ∧
    (fun C => canonicalEquiv '' C) '' {C | C ∈ center.cellsR ∧ IsCarrier center.B center.B C} =
      Set.range (fun p : Bool × Bool => quad p.1 p.2) ∪ Set.range half ∪ {corner} ∧
    adim wallS = 3 ∧ adim wallT = 3 ∧ (∀ l u, adim (quad l u) = 4) ∧ (∀ i, adim (half i) = 3) ∧
      adim corner = 2 ∧ (∀ C : Set (Coord → ℝ), adim (canonicalEquiv '' C) = adim C) :=
  NamedCells.center_cells_with_carrier_B

open Example21 Example21.CenterRegions Example21.NamedCells Example21.CenterGeometry in
/-- Figure 3. In the coordinates `ξ = α - β` and `ω = γ - η` the slice of `B` by the plane `α + β = 1/2`, `γ + η = 3/2` is the square `|ξ|, |ω| ≤ 1/2`, and `u₀`
is its center. The slices of the cells of `R` with carrier `B` are the four quadrants, the four half-axes and the center. -/
theorem fig2_slices :
    canonicalEquiv '' center.B = base ∧ u0 ∈ slicePlane ∧ sliceCoords u0 = (0, 0) ∧
    sliceCoords '' (base ∩ slicePlane) = {x | |x.1| ≤ 1/2 ∧ |x.2| ≤ 1/2} ∧
    (∀ l u : Bool, sliceCoords '' (quad l u ∩ slicePlane) =
      {x | |x.1| ≤ 1/2 ∧ |x.2| ≤ 1/2 ∧ (if l then 0 ≤ x.1 else x.1 ≤ 0) ∧ (if u then 0 ≤ x.2 else x.2 ≤ 0)}) ∧
    (∀ u : Bool, sliceCoords '' (halfS u ∩ slicePlane) =
      {x | x.1 = 0 ∧ |x.2| ≤ 1/2 ∧ (if u then 0 ≤ x.2 else x.2 ≤ 0)}) ∧
    (∀ l : Bool, sliceCoords '' (halfT l ∩ slicePlane) =
      {x | x.2 = 0 ∧ |x.1| ≤ 1/2 ∧ (if l then 0 ≤ x.1 else x.1 ≤ 0)}) ∧
    sliceCoords '' (corner ∩ slicePlane) = {(0, 0)} :=
  ⟨CenterGeometry.image_B, NamedCells.fig2_slices⟩

open Example21 Example21.CenterRegions Example21.NamedCells Example21.CenterGeometry in
/-- Supplement to Figure 3. In its slice of `B`, `L` is not affine on the band `|α - β| ≤ t`, for `0 < t ≤ 1/2`. -/
theorem fig2_L_not_affine_band (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    ¬ AffineOn center.L {u | u ∈ center.B ∧ u CenterSwitch.canonical.pa + u CenterSwitch.canonical.pb = 1 / 2 ∧
      u CenterSwitch.canonical.pg + u CenterSwitch.canonical.ph = 3 / 2 ∧
      |u CenterSwitch.canonical.pa - u CenterSwitch.canonical.pb| ≤ t} :=
  NamedCells.center_L_not_affine_across t ht ht'

open Example21 Example21.CenterRegions Example21.NamedCells Example21.CenterGeometry in
/-- Supplement to Figure 3. In its slice of `B`, `U` is not affine on the band `|γ - η| ≤ t`, for `0 < t ≤ 1/2`. -/
theorem fig2_U_not_affine_band (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    ¬ AffineOn center.U {u | u ∈ center.B ∧ u CenterSwitch.canonical.pa + u CenterSwitch.canonical.pb = 1 / 2 ∧
      u CenterSwitch.canonical.pg + u CenterSwitch.canonical.ph = 3 / 2 ∧
      |u CenterSwitch.canonical.pg - u CenterSwitch.canonical.ph| ≤ t} :=
  NamedCells.center_U_not_affine_across t ht ht'

/-- Figure 3 and Proposition 5.1. Every switch of `X` as in Section 4.2 has `q = c`, `I = {a, b}` and `J \ {q} = {g, h}`. On `B`, `L = max(α, β)` and `U =
min(γ, η)`. -/
theorem prop_5_1_X_LU : ∀ x : XSwitch XElem,
    x.q = XElem.c ∧ x.toSwitch.I = {XElem.a, XElem.b} ∧ x.toSwitch.Iᶜ \ {x.q} = {XElem.g, XElem.h} ∧
      ({x.a, x.b} : Set XElem) = {XElem.a, XElem.b} ∧ ({x.g', x.h'} : Set XElem) = {XElem.g, XElem.h} ∧
      ∀ u ∈ x.toSwitch.B, x.toSwitch.L u = max (u x.pa) (u x.pb) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph) :=
  Proofs.prop_5_1_X_LU_proved

section
local instance : DecidableLT XElem := decidableLTOfDecidableLE

open Polynomial in
/-- Proposition 5.1, proved as in the paper by the switches of `a, b, c, g, h` in this order. It does not use the face numbers of `ex_2_1`. -/
theorem prop_5_1_by_switches :
    facePoly (chainPolytope XElem) - facePoly (orderPolytope XElem) = X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  classical
  -- the switch of `c`: its change is `δ_B`
  obtain ⟨⟨x⟩, hc⟩ := prop_5_1_c_switch
  obtain ⟨-, -, hzero, -, -, -, hdelta⟩ := hc x
  obtain ⟨hq, hI, -⟩ := prop_5_1_X_LU x
  have hq' : x.toSwitch.q = XElem.c := hq
  have hBface : IsFace x.toSwitch.B x.toSwitch.B := IsFace.refl (Proofs.B_nonempty x.toSwitch)
  have hother : ∀ E, E ≠ x.toSwitch.B → (∑ᶠ (_ : IsFace x.toSwitch.B E), x.toSwitch.delta E) = 0 := by
    intro E hE
    by_cases hface : IsFace x.toSwitch.B E
    · simp only [finsum_eq_if, hface, ↓reduceIte]
      exact hzero E hface hE
    · simp only [finsum_eq_if, hface, ↓reduceIte]
  have hsum : ∑ᶠ (E : Set (x.toSwitch.P' → ℝ)) (_ : IsFace x.toSwitch.B E), x.toSwitch.delta E =
      x.toSwitch.delta x.toSwitch.B := by
    rw [finsum_eq_single _ x.toSwitch.B hother, finsum_eq_if]
    simp only [hBface, ↓reduceIte]
  have h3 := (lemma_3_2 x.toSwitch).2.1.trans (lemma_3_2 x.toSwitch).2.2
  rw [hsum, hdelta, hq', hI] at h3
  -- the switches of `a`, `b`, `g`, `h` change nothing
  have h1 : facePoly (chainOrderPolytope XElem (insert XElem.a ∅)) = facePoly (chainOrderPolytope XElem ∅) :=
    (prop_5_1_other_switches Proofs.AddV170.switchXa).2.2 (by decide)
  have h2 : facePoly (chainOrderPolytope XElem (insert XElem.b {XElem.a})) =
      facePoly (chainOrderPolytope XElem {XElem.a}) :=
    (prop_5_1_other_switches Proofs.AddV170.switchXb).2.2 (by decide)
  have h4 : facePoly (chainOrderPolytope XElem (insert XElem.g {XElem.c, XElem.a, XElem.b})) =
      facePoly (chainOrderPolytope XElem {XElem.c, XElem.a, XElem.b}) :=
    (prop_5_1_other_switches Proofs.AddV170.switchXg).2.2 (by decide)
  have h5 : facePoly (chainOrderPolytope XElem (insert XElem.h {XElem.g, XElem.c, XElem.a, XElem.b})) =
      facePoly (chainOrderPolytope XElem {XElem.g, XElem.c, XElem.a, XElem.b}) :=
    (prop_5_1_other_switches Proofs.AddV170.switchXh).2.2 (by decide)
  -- the ideals along `a, b, c, g, h`
  have e1 : (insert XElem.a ∅ : Set XElem) = {XElem.a} := Set.ext (by decide)
  have e2 : (insert XElem.b {XElem.a} : Set XElem) = {XElem.a, XElem.b} := Set.ext (by decide)
  have e5 : (insert XElem.h {XElem.g, XElem.c, XElem.a, XElem.b} : Set XElem) = Set.univ :=
    Set.eq_univ_of_forall (by decide)
  rw [e1] at h1
  rw [e2] at h2
  rw [← chainOrderPolytope_univ, ← chainOrderPolytope_empty, ← e5]
  linear_combination h5 + h4 + h3 + h2 + h1

end

/-- Proposition 5.2. For every `n = m+5 ≥ 5` the poset `P_n` has `n` elements, contains `X`, and satisfies `F_{C(P_n)} - F_{O(P_n)} = t²(1+t)^(n-3)`. -/
theorem prop_5_2 (m : ℕ) :
    Fintype.card (sharpFamily m) = m + 5 ∧ ContainsX (sharpFamily m) ∧
    facePoly (chainPolytope (sharpFamily m)) - facePoly (orderPolytope (sharpFamily m)) = gapPoly (m + 5) :=
  prop_5_2_proved m

/-- Proposition 5.2, the pyramids, for every poset `P` and `P` with a new least element `0̂`. A point `w` of `ℝ^P` gets the coordinate 0 at `0̂`. For `0 ≤ θ ≤
1` the points of the new order polytope with coordinate `θ` at `0̂` are the points `θ·1 + (1-θ)w` with `w ∈ O(P)`, where `1` is the vector with all coordinates
1. The new order polytope is the pyramid over `O(P)` with apex `1`. Every maximal chain contains `0̂`. The points of the new chain polytope with coordinate `θ`
at `0̂` are the points `θ·e + (1-θ)w` with `w ∈ C(P)`, where `e` is the unit vector of `0̂`. The new chain polytope is the pyramid over `C(P)` with apex `e`. -/
theorem sec5_bottom_pyramids (P : Type*) [Fintype P] [PartialOrder P] :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      {v | v ∈ orderPolytope (WithBot P) ∧ v ⊥ = θ} =
        (fun w : P → ℝ => θ • orderBottomApex + (1 - θ) • bottomLift w) '' orderPolytope P) ∧
    orderPolytope (WithBot P) = convexHull ℝ (insert orderBottomApex (bottomLift '' orderPolytope P)) ∧
    orderBottomApex ∉ affineSpan ℝ (bottomLift '' orderPolytope P) ∧
    (∀ pp : WithBot P, orderBottomApex (P := P) pp = 1) ∧
    (∀ K : Set (WithBot P), IsMaxChain (· ≤ ·) K → ⊥ ∈ K) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      {x | x ∈ chainPolytope (WithBot P) ∧ x ⊥ = θ} =
        (fun w : P → ℝ => θ • chainBottomApex + (1 - θ) • bottomLift w) '' chainPolytope P) ∧
    chainPolytope (WithBot P) = convexHull ℝ (insert chainBottomApex (bottomLift '' chainPolytope P)) ∧
    chainBottomApex ∉ affineSpan ℝ (bottomLift '' chainPolytope P) ∧
    chainBottomApex (P := P) ⊥ = 1 ∧ (∀ pp : P, chainBottomApex (P := P) pp = 0) :=
  Proofs.AddV170.bottom_pyramids_proved P

/-- Theorem 4.1, sharpness. For every `n ≥ 5` some poset with `n` elements that contains `X` attains equality in all dimensions at once. -/
theorem thm_4_1_sharp (n : ℕ) (hn : 5 ≤ n) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P), Fintype.card P = n ∧ ContainsX P ∧
      ∀ k, (fNum (chainPolytope P) k : ℤ) - fNum (orderPolytope P) k = (gapPoly n).coeff k := by
  obtain ⟨hcard, hX, hpoly⟩ := prop_5_2 (n - 5)
  have hn : n - 5 + 5 = n := by omega
  rw [hn] at hcard hpoly
  refine ⟨sharpFamily (n - 5), inferInstance, inferInstance, hcard, hX, fun k => ?_⟩
  have := congrArg (fun p => Polynomial.coeff p k) hpoly
  simpa only [coeff_sub, Proofs.facePoly_coeff] using this

/-- Corollary 5.3. For a poset `P` with `n` elements and `2 ≤ k ≤ n-1` the following are equivalent: `f_k(O(P)) = f_k(C(P))`, `P` does not contain `X`, and
`O(P)` and `C(P)` are unimodularly equivalent. -/
theorem cor_5_3
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] (k : ℕ) (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card P - 1) :
    (fNum (orderPolytope P) k = fNum (chainPolytope P) k ↔ ¬ ContainsX P) ∧
    (¬ ContainsX P ↔ UnimodEquiv (orderPolytope P) (chainPolytope P)) := by
  refine ⟨⟨fun heq hX => ?_, fun hnX => sec2_unimod_same_fvector _ _ ((thm_2_2 P).mpr hnX) k⟩,
    (thm_2_2 P).symm⟩
  have hgap := thm_4_1_binom P hX k hk2 hkn
  have hpos : 0 < Nat.choose (Fintype.card P - 3) (k - 2) := Nat.choose_pos (by omega)
  omega

/-- Theorem 1.2, for every poset `P` with `n ≥ 2` elements. (a) `f_k(O(P)) ≤ f_k(C(P))` for every `k`. (b) For `2 ≤ k ≤ n-1`, `f_k(O(P)) = f_k(C(P))` if and
only if `O(P)` and `C(P)` are unimodularly equivalent. (c) `f_1(O(P)) = f_1(C(P))`, while `O(Q)` and `C(Q)` are not unimodularly equivalent if `Q` contains `X`,
in particular for `Q = X`. -/
theorem thm_1_2
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] (_hn : 2 ≤ Fintype.card P) :
    (∀ k, fNum (orderPolytope P) k ≤ fNum (chainPolytope P) k) ∧
    (∀ k, 2 ≤ k → k ≤ Fintype.card P - 1 →
      (fNum (orderPolytope P) k = fNum (chainPolytope P) k ↔ UnimodEquiv (orderPolytope P) (chainPolytope P))) ∧
    fNum (orderPolytope P) 1 = fNum (chainPolytope P) 1 ∧
    (fNum (orderPolytope XElem) 1 = fNum (chainPolytope XElem) 1 ∧
      ¬ UnimodEquiv (orderPolytope XElem) (chainPolytope XElem)) ∧
    (∀ (Q : Type u) [Fintype Q] [PartialOrder Q] [DecidableEq Q], ContainsX Q →
      fNum (orderPolytope Q) 1 = fNum (chainPolytope Q) 1 ∧ ¬ UnimodEquiv (orderPolytope Q) (chainPolytope Q)) :=
  ⟨fourier_thm_1_1 P, fun k hk2 hkn => (cor_5_3 P k hk2 hkn).1.trans (cor_5_3 P k hk2 hkn).2,
    sec1_edges_agree P, ⟨by rw [(ex_2_1 1).1, (ex_2_1 1).2]; rfl, sec1_X_not_unimod⟩,
    fun Q _ _ _ hX => ⟨sec1_edges_agree Q, sec2_containsX_not_unimod Q hX⟩⟩

/-- The answer to Conjecture 1.1 in the definitions of the paper, for every poset `P` with `d > 1` elements. (a) `f_i(O(P)) ≤ f_i(C(P))` for `1 ≤ i ≤ d-1`. (b)
If `f_i(O(P)) = f_i(C(P))` for some `i` with `2 ≤ i ≤ d-1`, then `O(P)` and `C(P)` are unimodularly equivalent. For `i = 1` this is false: `O(X)` and `C(X)`
have the same number of edges and are not unimodularly equivalent. -/
theorem conj_1_1_resolved_paper :
    (∀ (P : Type u) [Fintype P] [PartialOrder P], 1 < Fintype.card P → ∀ i, 1 ≤ i → i ≤ Fintype.card P - 1 →
      fNum (orderPolytope P) i ≤ fNum (chainPolytope P) i) ∧
    (∀ (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P], 1 < Fintype.card P → ∀ i, 2 ≤ i →
      i ≤ Fintype.card P - 1 → fNum (orderPolytope P) i = fNum (chainPolytope P) i →
      UnimodEquiv (orderPolytope P) (chainPolytope P)) ∧
    (fNum (orderPolytope XElem) 1 = fNum (chainPolytope XElem) 1 ∧
      ¬ UnimodEquiv (orderPolytope XElem) (chainPolytope XElem)) := by
  refine ⟨fun P _ _ _ i _ _ => fourier_thm_1_1 P i, fun P _ _ _ _ i hi2 hin heq => ?_, ?_, sec1_X_not_unimod⟩
  · exact (thm_2_2 P).mpr ((cor_5_3 P i hi2 hin).1.mp heq)
  · rw [(ex_2_1 1).1, (ex_2_1 1).2]; rfl

/-- The answer to Conjecture 1.1 (Hibi and Li, 2016, Conjecture 2.4), in their own definitions, for every poset `P` with `d > 1` elements. (a) is true:
`f_i(O(P)) ≤ f_i(C(P))` for `1 ≤ i ≤ d-1`. (b) is true for `2 ≤ i ≤ d-1`: if `f_i(O(P)) = f_i(C(P))` for one such `i`, then `O(P)` and `C(P)` are unimodularly
equivalent. For `i = 1` part (b) is false: `O(X)` and `C(X)` have the same number of edges and are not unimodularly equivalent. -/
theorem conj_1_1_resolved :
    (∀ (P : Type u) [Fintype P] [PartialOrder P], 1 < Fintype.card P → ∀ i, 1 ≤ i → i ≤ Fintype.card P - 1 →
      fNum (orderPolytopeHL P) i ≤ fNum (chainPolytopeHL P) i) ∧
    (∀ (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P], 1 < Fintype.card P → ∀ i, 2 ≤ i →
      i ≤ Fintype.card P - 1 → fNum (orderPolytopeHL P) i = fNum (chainPolytopeHL P) i →
      UnimodEquivHL (orderPolytopeHL P) (chainPolytopeHL P)) ∧
    (fNum (orderPolytopeHL XElem) 1 = fNum (chainPolytopeHL XElem) 1 ∧
      ¬ UnimodEquivHL (orderPolytopeHL XElem) (chainPolytopeHL XElem)) := by
  classical
  have hO : ∀ (P : Type u) [Fintype P] [PartialOrder P] (i : ℕ),
      fNum (orderPolytopeHL P) i = fNum (orderPolytope P) i := fun P _ _ i => by
    classical
    exact (sec2_unimod_same_fvector _ _ (sec2_footnote_HL_convention P).2 i).symm
  have hU : ∀ (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P],
      UnimodEquivHL (orderPolytopeHL P) (chainPolytopeHL P) ↔ UnimodEquiv (orderPolytope P) (chainPolytope P) :=
    fun P _ _ _ => by
      have hfoot := (sec2_footnote_HL_convention P).2
      rw [sec2_HL_chain_convention P, sec2_HL_unimod_convention]
      exact ⟨fun h => hfoot.trans h, fun h => hfoot.symm.trans h⟩
  obtain ⟨ha, hb, hc⟩ := conj_1_1_resolved_paper
  refine ⟨fun P _ _ hd i h1 hi => ?_, fun P _ _ _ hd i h2 hi heq => ?_, ?_, ?_⟩
  · rw [hO P i, sec2_HL_chain_convention P]; exact ha P hd i h1 hi
  · rw [hO P i, sec2_HL_chain_convention P] at heq
    exact (hU P).mpr (hb P hd i h2 hi heq)
  · rw [(sec2_unimod_same_fvector _ _ (sec2_footnote_HL_convention XElem).2 1).symm,
      sec2_HL_chain_convention XElem]
    exact hc.1
  · rw [sec2_HL_chain_convention XElem, sec2_HL_unimod_convention]
    exact fun h => hc.2 ((sec2_footnote_HL_convention XElem).2.trans h)

/-! ### Section 5: further sentences and proof steps -/

/-- Proposition 5.2, a step of the proof. A new least element multiplies `F_{C(P_m)} - F_{O(P_m)}` by `1 + t`. -/
theorem sec5_pyramid_step : ∀ m, facePoly (chainPolytope (sharpFamily (m + 1))) -
    facePoly (orderPolytope (sharpFamily (m + 1))) =
      (1 + X) * (facePoly (chainPolytope (sharpFamily m)) - facePoly (orderPolytope (sharpFamily m))) :=
  Proofs.sec5_pyramid_step

/-- Corollary 5.3, a step of the proof. For `n ≥ 5` and `2 ≤ k ≤ n-1` the coefficient of `t^k` in `t²(1+t)^(n-3)` is `binom(n-3, k-2)`, and this is at least 1.
-/
theorem cor_5_3_gap_coefficient (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (gapPoly n).coeff k = (Nat.choose (n - 3) (k - 2) : ℤ) ∧ 1 ≤ Nat.choose (n - 3) (k - 2) := by
  exact Proofs.cor_5_3_gap_coefficient n k hn hk hkn

end HibiLi.Paper
