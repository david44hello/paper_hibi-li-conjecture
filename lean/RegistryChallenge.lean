/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib

@[expose] public section

/-! # The Hibi–Li conjecture on the face numbers of order and chain polytopes

Statements of the numbered results of the paper. A finite poset `P` has an order polytope `O(P)` and a
chain polytope `C(P)`. `f_k` counts the faces of dimension `k`, and `F_Q(t) = Σ_k f_k(Q) t^k`. `X` is the
poset with five elements and `a, b < c < g, h`.

No statement has a result of another work among its hypotheses. Only Mathlib is imported. -/

namespace HibiLi
open Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
/-- A polytope is the convex hull of finitely many points. The empty set is allowed. -/
def IsPolytope (Q : Set V) : Prop := ∃ S : Finset V, Q = convexHull ℝ (S : Set V)
/-- `F` is a nonempty face of `Q`: the set of points of `Q` at which a continuous linear functional is largest. If `Q` is not empty, `Q` itself is a face. -/
def IsFace (Q F : Set V) : Prop := F.Nonempty ∧ IsExposed ℝ Q F
/-- The affine dimension of a nonempty set. It is 0 for the empty set. (`finrank` is also 0 for an infinite dimension, which does not occur in `ℝ^ι`.) -/
noncomputable def adim (F : Set V) : ℕ := Module.finrank ℝ (vectorSpan ℝ F)
/-- The nonempty faces of `Q` of dimension `j`. -/
def faces (Q : Set V) (j : ℕ) : Set (Set V) := {F | IsFace Q F ∧ adim F = j}
/-- The face number `f_j(Q)`, the number of faces of `Q` of dimension `j`. (`ncard` is 0 for an infinite set. Polytopes have finitely many faces.) -/
noncomputable def fNum (Q : Set V) (j : ℕ) : ℕ := (faces Q j).ncard
/-- The number of `j`-dimensional members of a family of cells. (`ncard` is 0 for an infinite set. The families `S`, `T` and `R` are finite, see
`sec3_subdivisions` in the library.) -/
noncomputable def cellNum (K : Set (Set V)) (j : ℕ) : ℕ := {A ∈ K | adim A = j}.ncard
/-- `E` is the carrier of `C` in `B`: the smallest face of `B` that contains `C`. -/
def IsCarrier (B E C : Set V) : Prop :=
  IsFace B E ∧ C ⊆ E ∧ ∀ E', IsFace B E' → C ⊆ E' → E ⊆ E'

section Poly
variable (N : ℕ)
/-- The face polynomial `F_Q(t) = Σ_j f_j(Q) t^j`, summed over `j ≤ N`. -/
noncomputable def facePolyUpTo (Q : Set V) : ℤ[X] :=
  ∑ j ∈ Finset.range (N + 1), C (fNum Q j : ℤ) * X ^ j
/-- The polynomial `Σ_j (number of j-cells of K) t^j`, summed over `j ≤ N`. -/
noncomputable def cellPolyUpTo (K : Set (Set V)) : ℤ[X] :=
  ∑ j ∈ Finset.range (N + 1), C (cellNum K j : ℤ) * X ^ j

end Poly

section Coord
variable {ι : Type*} [Fintype ι]
/-- The face polynomial `F_Q` of a subset of `ℝ^ι`. No face has a larger dimension than `|ι|`. -/
noncomputable def facePoly (Q : Set (ι → ℝ)) : ℤ[X] := facePolyUpTo (Fintype.card ι) Q
/-- The polynomial of a family of cells in `ℝ^ι`. -/
noncomputable def cellPoly (K : Set (Set (ι → ℝ))) : ℤ[X] := cellPolyUpTo (Fintype.card ι) K

end Coord

end HibiLi

namespace HibiLi
open Finset
variable (P : Type*) [Fintype P] [PartialOrder P]
/-- A chain of `P`: a finite totally ordered subset. The empty set is a chain. -/
def IsChainSet (K : Finset P) : Prop := IsChain (· ≤ ·) (K : Set P)
/-- The order polytope `O(P) = {v ∈ [0,1]^P : v_p ≤ v_q whenever p ≤ q}`. -/
def orderPolytope : Set (P → ℝ) :=
  {v | (∀ p, 0 ≤ v p ∧ v p ≤ 1) ∧ ∀ p q, p ≤ q → v p ≤ v q}
/-- The chain polytope `C(P) = {x ∈ ℝ_{≥0}^P : Σ_{p∈K} x_p ≤ 1 for every chain K}`. -/
def chainPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChainSet P K → ∑ p ∈ K, x p ≤ 1}
/-- The chain-order polytope `O_I(P)` of an order ideal `I`: chain coordinates on `I`, order coordinates on `J = P \ I`. The inequalities are `x_p ≥ 0` for `p ∈
I`, `0 ≤ y_r ≤ 1` for `r ∈ J`, `y_r ≤ y_{r'}` for `r ≤ r'` in `J`, `Σ_{p∈K} x_p ≤ y_r` for `r ∈ J` and every chain `K ⊆ I` below `r`, and `Σ_{p∈K} x_p ≤ 1` for
every chain `K ⊆ I`. -/
def chainOrderPolytope (I : Set P) : Set (P → ℝ) :=
  {x | (∀ p ∈ I, 0 ≤ x p) ∧
       (∀ r ∉ I, 0 ≤ x r ∧ x r ≤ 1) ∧
       (∀ r r', r ∉ I → r' ∉ I → r ≤ r' → x r ≤ x r') ∧
       (∀ r ∉ I, ∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → (∀ p ∈ K, p < r) → ∑ p ∈ K, x p ≤ x r) ∧
       (∀ K : Finset P, (↑K ⊆ I) → IsChainSet P K → ∑ p ∈ K, x p ≤ 1)}
/-- `P` contains `X`: there are elements with `a, b < c < g, h`, where `a, b` are incomparable and `g, h` are incomparable. -/
def ContainsX : Prop :=
  ∃ a b c g h : P, a < c ∧ b < c ∧ c < g ∧ c < h ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ g ≤ h ∧ ¬ h ≤ g
/-- `Q` and `Q'` are unimodularly equivalent: `Q' = M(Q) + w` with an integral matrix `M` of determinant `±1` and an integral vector `w`. -/
def UnimodEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Set (ι → ℝ)) : Prop :=
  ∃ M : Matrix ι ι ℤ, (M.det = 1 ∨ M.det = -1) ∧ ∃ w : ι → ℤ,
    Q' = (fun v => (M.map (Int.cast : ℤ → ℝ)).mulVec v + (fun i => (w i : ℝ))) '' Q
/-- The order polytope as Hibi and Li define it: `0 ≤ a_i ≤ 1`, and `a_i ≥ a_j` whenever `x_i ≤ x_j`. -/
def orderPolytopeHL : Set (P → ℝ) :=
  {v | (∀ p, 0 ≤ v p ∧ v p ≤ 1) ∧ ∀ p q, p ≤ q → v q ≤ v p}
/-- The chain polytope as Hibi and Li define it: `a_i ≥ 0`, and the sum over every maximal chain is at most 1. -/
def chainPolytopeHL : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsMaxChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1}
/-- Unimodular equivalence as Hibi and Li define it: `Q' = f_U(Q) + w` with `f_U(v) = vU`, a row vector times a matrix. -/
def UnimodEquivHL {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Set (ι → ℝ)) : Prop :=
  ∃ U : Matrix ι ι ℤ, (U.det = 1 ∨ U.det = -1) ∧ ∃ w : ι → ℤ,
    Q' = (fun v => Matrix.vecMul v (U.map (Int.cast : ℤ → ℝ)) + (fun i => (w i : ℝ))) '' Q

end HibiLi

namespace HibiLi
/-- The five elements of the poset `X`, with `a, b < c < g, h`. -/
inductive XElem
  | a | b | c | g | h
  deriving DecidableEq, Repr

namespace XElem
instance : Fintype XElem :=
  ⟨{a, b, c, g, h}, by intro x; cases x <;> simp⟩
/-- The level of an element of `X`. -/
def rank : XElem → ℕ
  | a => 0 | b => 0 | c => 1 | g => 2 | h => 2
/-- The order of `X`: `x ≤ y` if `x = y` or `x` has a smaller level than `y`. -/
def le (x y : XElem) : Prop := x = y ∨ x.rank < y.rank
instance : DecidableRel le := fun x y => by unfold le; infer_instance
instance : PartialOrder XElem where
  le := le
  le_refl x := Or.inl rfl
  le_trans x y z := by
    unfold le; cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by
    unfold le; cases x <;> cases y <;> decide
instance : DecidableRel (α := XElem) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y))

end XElem
/-- The posets `P_n` of Proposition 5.2: `sharpFamily m = P_{m+5}`. `P_5 = X`, and `P_{n+1}` is `P_n` with a new least element. -/
def sharpFamily : ℕ → Type
  | 0 => XElem
  | m + 1 => WithBot (sharpFamily m)
instance sharpFamily.instPartialOrder : (m : ℕ) → PartialOrder (sharpFamily m)
  | 0 => inferInstanceAs (PartialOrder XElem)
  | m + 1 => letI := sharpFamily.instPartialOrder m; inferInstanceAs (PartialOrder (WithBot (sharpFamily m)))
instance sharpFamily.instFintype : (m : ℕ) → Fintype (sharpFamily m)
  | 0 => inferInstanceAs (Fintype XElem)
  | m + 1 => letI := sharpFamily.instFintype m; inferInstanceAs (Fintype (WithBot (sharpFamily m)))

end HibiLi

namespace HibiLi
open Finset Polynomial
/-- The data of one switch: an order ideal `I` and an element `q` that is minimal in `J = P \ I`. -/
structure Switch (P : Type*) [Fintype P] [PartialOrder P] where
  I : Set P
  isLowerSet : IsLowerSet I
  q : P
  q_notMem : q ∉ I
  q_minimal : ∀ p, p < q → p ∈ I

namespace Switch
variable {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
/-- `P' = P \ {q}` with the induced order. -/
abbrev P' := {p : P // p ≠ s.q}
noncomputable instance : Fintype s.P' := by classical exact inferInstance
/-- The ideal `I` as a subset of `P'`. -/
def I' : Set s.P' := {p | p.1 ∈ s.I}
/-- The base polytope `B = O_I(P')`. -/
def B : Set (s.P' → ℝ) := chainOrderPolytope s.P' s.I'
/-- The chains `K ⊆ I` with `p < q` for all `p ∈ K`. The empty chain counts. -/
noncomputable def lowBranches : Finset (Finset s.P') := by
  classical exact univ.filter (fun K => (↑K ⊆ s.I') ∧ IsChainSet s.P' K ∧ ∀ p ∈ K, p.1 < s.q)
lemma lowBranches_nonempty : s.lowBranches.Nonempty := by
  classical
  refine ⟨∅, ?_⟩
  simp [lowBranches, IsChainSet]
/-- The chain sum `Σ_{p∈K} u_p`. -/
def chainSum (K : Finset s.P') (u : s.P' → ℝ) : ℝ := ∑ p ∈ K, u p
/-- `L(u)`, the largest sum `Σ_{p∈K} u_p` over all chains `K ⊆ I` with `p < q` for all `p ∈ K`. -/
noncomputable def L (u : s.P' → ℝ) : ℝ := s.lowBranches.sup' s.lowBranches_nonempty (fun K => s.chainSum K u)
/-- The terms in the minimum `U`: `none` stands for the constant 1, `some r` with `r > q` for the coordinate `u_r`. -/
noncomputable def upBranches : Finset (Option s.P') := by
  classical exact insert none ((univ.filter (fun r : s.P' => s.q < r.1)).image some)
lemma upBranches_nonempty : s.upBranches.Nonempty := by
  classical exact ⟨none, by simp [upBranches]⟩
/-- The value of a term of `U` at `u`. -/
def upVal : Option s.P' → (s.P' → ℝ) → ℝ
  | none, _ => 1
  | some r, u => u r
/-- `U(u) = min({u_r : r > q} ∪ {1})`. -/
noncomputable def U (u : s.P' → ℝ) : ℝ := s.upBranches.inf' s.upBranches_nonempty (fun j => s.upVal j u)
/-- The set of points of `B` at which `L` equals the sum over `K`. It is used for the chains `K` in `lowBranches`. -/
def domL (K : Finset s.P') : Set (s.P' → ℝ) := {u | u ∈ s.B ∧ s.L u = s.chainSum K u}
/-- The set of points of `B` at which `U` equals the term `j`. It is used for the terms `j` in `upBranches`. -/
def domU (j : Option s.P') : Set (s.P' → ℝ) := {u | u ∈ s.B ∧ s.U u = s.upVal j u}
/-- The cells of the subdivision `S` of `B`: the nonempty faces of the full-dimensional sets `domL K`. -/
def cellsS : Set (Set (s.P' → ℝ)) :=
  {C | ∃ K ∈ s.lowBranches, adim (s.domL K) = Fintype.card s.P' ∧ IsFace (s.domL K) C}
/-- The cells of the subdivision `T` of `B`: the nonempty faces of the full-dimensional sets `domU j`. -/
def cellsT : Set (Set (s.P' → ℝ)) :=
  {C | ∃ j ∈ s.upBranches, adim (s.domU j) = Fintype.card s.P' ∧ IsFace (s.domU j) C}
/-- The cells of the common refinement `R` of `S` and `T`: the nonempty intersections of a cell of `S` with a cell of `T`. -/
def cellsR : Set (Set (s.P' → ℝ)) :=
  {C | C.Nonempty ∧ ∃ A ∈ s.cellsS, ∃ D ∈ s.cellsT, C = A ∩ D}
/-- The restriction `K|_E` of a family of cells to a face `E`: the nonempty intersections of its cells with `E`. -/
def restrict (K : Set (Set (s.P' → ℝ))) (E : Set (s.P' → ℝ)) : Set (Set (s.P' → ℝ)) :=
  {C | C.Nonempty ∧ ∃ A ∈ K, C = A ∩ E}
/-- The number of `k`-cells of the family `K` whose carrier is `E`. (`ncard` is 0 for an infinite set. The families `S`, `T` and `R` are finite, see
`sec3_subdivisions` in the library.) -/
noncomputable def carrierNum (K : Set (Set (s.P' → ℝ))) (E : Set (s.P' → ℝ)) (k : ℕ) : ℕ :=
  {C | C ∈ K ∧ adim C = k ∧ IsCarrier s.B E C}.ncard
/-- `δ_{E,k} = ρ_E(k) - σ_E(k) - τ_E(k) + 1_{k = dim E}`, where `ρ_E`, `σ_E`, `τ_E` count the cells of `R`, `S`, `T` with carrier `E`. -/
noncomputable def deltaCoeff (E : Set (s.P' → ℝ)) (k : ℕ) : ℤ :=
  (s.carrierNum s.cellsR E k : ℤ) - s.carrierNum s.cellsS E k - s.carrierNum s.cellsT E k +
    (if k = adim E then 1 else 0)
/-- The local term `δ_E(t) = Σ_k δ_{E,k} t^k`. -/
noncomputable def delta (E : Set (s.P' → ℝ)) : ℤ[X] :=
  ∑ k ∈ range (Fintype.card s.P' + 1), C (s.deltaCoeff E k) * X ^ k
/-- Definition 3.3. `S` and `T` are transverse relative to the faces of `B`: for every face `E` and every point of its relative interior, the cells `A` of
`S|_E` and `D` of `T|_E` that contain the point in their relative interiors satisfy `dim(A ∩ D) + dim E = dim A + dim D`. -/
def Transverse : Prop :=
  ∀ E, IsFace s.B E → ∀ x ∈ intrinsicInterior ℝ E,
    ∀ A ∈ s.restrict s.cellsS E, ∀ D ∈ s.restrict s.cellsT E,
      x ∈ intrinsicInterior ℝ A → x ∈ intrinsicInterior ℝ D →
        adim (A ∩ D) + adim E = adim A + adim D
/-- `R(Y)` of Lemma 3.5: the cells of `R` that are contained in `Y` and have the dimension of `Y`. -/
def RR (Y : Set (s.P' → ℝ)) : Set (Set (s.P' → ℝ)) :=
  {R | R ∈ s.cellsR ∧ R ⊆ Y ∧ adim R = adim Y}
/-- The cells of `K|_E` of dimension `dim E`. -/
def topCells (K : Set (Set (s.P' → ℝ))) (E : Set (s.P' → ℝ)) : Set (Set (s.P' → ℝ)) :=
  {A | A ∈ s.restrict K E ∧ adim A = adim E}
/-- Two cells `A` of `S|_E` and `D` of `T|_E` of dimension `dim E` are joined when `A ∩ D` is a cell of `R|_E` of the same dimension. -/
def graphAdj (E : Set (s.P' → ℝ)) :
    (s.topCells s.cellsS E ⊕ s.topCells s.cellsT E) → (s.topCells s.cellsS E ⊕ s.topCells s.cellsT E) → Prop
  | .inl A, .inr D => A.1 ∩ D.1 ∈ s.topCells s.cellsR E
  | .inr D, .inl A => A.1 ∩ D.1 ∈ s.topCells s.cellsR E
  | _, _ => False
/-- The bipartite graph `G_E` of Lemma 3.5(ii). -/
def graphG (E : Set (s.P' → ℝ)) : SimpleGraph (s.topCells s.cellsS E ⊕ s.topCells s.cellsT E) where
  Adj := s.graphAdj E
  symm := ⟨fun x y hxy => by cases x <;> cases y <;> simp_all [graphAdj]⟩
  loopless := ⟨fun x hx => by cases x <;> simp_all [graphAdj]⟩

end Switch

end HibiLi

namespace HibiLi
open Polynomial
/-- The polynomial `t²(1+t)^(n-3)` of Theorem 4.1, for `n ≥ 3`. The theorems use it for `n ≥ 5`. -/
noncomputable def gapPoly (n : ℕ) : ℤ[X] := X ^ 2 * (1 + X) ^ (n - 3)
/-- `f` agrees with an affine function on `D`. -/
def AffineOn {ι : Type*} (f : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)) : Prop :=
  ∃ g : (ι → ℝ) →ᵃ[ℝ] ℝ, ∀ u ∈ D, f u = g u
/-- The elements `a, b, c, g, h` of `P` form a copy of `X`. -/
def IsXCopy {P : Type*} [PartialOrder P] (a b c g h : P) : Prop :=
  a < c ∧ b < c ∧ c < g ∧ c < h ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ g ≤ h ∧ ¬ h ≤ g
/-- The hypothesis of Lemma 4.2 at a point `w` in the relative interior of a face `E` of `B`. A convex neighborhood `N` of `w` in `E` meets only two top cells
of `S|_E`, which cut `N` along the hyperplane `φ = φ(w)`, and only two top cells of `T|_E`, which cut `N` along `ψ = ψ(w)`. On the directions of `E` the
functionals `φ` and `ψ` are linearly independent. -/
def CrossingAt {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ)) (w : s.P' → ℝ) :
    Prop :=
  w ∈ intrinsicInterior ℝ E ∧
  ∃ N : Set (s.P' → ℝ), Convex ℝ N ∧ N ⊆ E ∧ N ∈ nhdsWithin w E ∧
  ∃ (S₁ S₂ T₁ T₂ : Set (s.P' → ℝ)) (φ ψ : (s.P' → ℝ) →ₗ[ℝ] ℝ),
    S₁ ∈ s.topCells s.cellsS E ∧ S₂ ∈ s.topCells s.cellsS E ∧
    T₁ ∈ s.topCells s.cellsT E ∧ T₂ ∈ s.topCells s.cellsT E ∧
    (∀ A ∈ s.topCells s.cellsS E, (A ∩ N).Nonempty → A = S₁ ∨ A = S₂) ∧
    (∀ D ∈ s.topCells s.cellsT E, (D ∩ N).Nonempty → D = T₁ ∨ D = T₂) ∧
    S₁ ∩ N = {u ∈ N | φ w ≤ φ u} ∧ S₂ ∩ N = {u ∈ N | φ u ≤ φ w} ∧
    T₁ ∩ N = {u ∈ N | ψ w ≤ ψ u} ∧ T₂ ∩ N = {u ∈ N | ψ u ≤ ψ w} ∧
    LinearIndependent ℝ ![φ.domRestrict (vectorSpan ℝ E), ψ.domRestrict (vectorSpan ℝ E)]
/-- The data of Section 4.2: a copy of `X` in `P`, an element `q ≥ c` such that the elements above `q` do not form a chain but the elements above any `r > q`
do, and two incomparable upper covers `g'`, `h'` of `q`. -/
structure XSwitch (P : Type*) [Fintype P] [PartialOrder P] where
  a : P
  b : P
  c : P
  g : P
  h : P
  isX : IsXCopy a b c g h
  q : P
  c_le_q : c ≤ q
  q_not_chain : ¬ IsChain (· ≤ ·) (Set.Ioi q)
  q_max : ∀ r, q < r → IsChain (· ≤ ·) (Set.Ioi r)
  g' : P
  h' : P
  q_covby_g' : q ⋖ g'
  q_covby_h' : q ⋖ h'
  g'_ne_h' : g' ≠ h'
  g'_h'_incomp : ¬ g' ≤ h' ∧ ¬ h' ≤ g'

namespace XSwitch
variable {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
/-- The switch of `q`, where `I` is the set of all elements that are not `≥ q`. -/
def toSwitch : Switch P where
  I := (Set.Ici x.q)ᶜ
  isLowerSet := fun _ _ hle hb ha => hb (le_trans ha hle)
  q := x.q
  q_notMem := fun h => h le_rfl
  q_minimal := fun _ hp hge => absurd (lt_of_lt_of_le hp hge) (lt_irrefl _)
/-- The face `E₀` of `B`: the chain coordinates other than `a, b` are 0, and the order coordinates other than `g', h'` are 1. -/
def E0 : Set (x.toSwitch.P' → ℝ) :=
  {u | u ∈ x.toSwitch.B ∧
    (∀ p : x.toSwitch.P', p.1 ∈ x.toSwitch.I → p.1 ≠ x.a → p.1 ≠ x.b → u p = 0) ∧
    (∀ r : x.toSwitch.P', r.1 ∉ x.toSwitch.I → r.1 ≠ x.g' → r.1 ≠ x.h' → u r = 1)}
lemma a_lt_q : x.a < x.q := lt_of_lt_of_le x.isX.1 x.c_le_q
lemma b_lt_q : x.b < x.q := lt_of_lt_of_le x.isX.2.1 x.c_le_q
/-- The coordinate `α = x_a`. -/
def pa : x.toSwitch.P' := ⟨x.a, x.a_lt_q.ne⟩
/-- The coordinate `β = x_b`. -/
def pb : x.toSwitch.P' := ⟨x.b, x.b_lt_q.ne⟩
/-- The coordinate `γ = y_{g'}`. -/
def pg : x.toSwitch.P' := ⟨x.g', x.q_covby_g'.lt.ne'⟩
/-- The coordinate `η = y_{h'}`. -/
def ph : x.toSwitch.P' := ⟨x.h', x.q_covby_h'.lt.ne'⟩
/-- The four coordinates `α, β, γ, η`. The other coordinates form `ζ`. -/
def special : Set x.toSwitch.P' := {x.pa, x.pb, x.pg, x.ph}
/-- The point `u₀`: `(α,β,γ,η) = (1/4,1/4,3/4,3/4)`, the other chain coordinates are 0, the other order coordinates are 1. -/
noncomputable def u0 : x.toSwitch.P' → ℝ := by
  classical
  exact fun p => if p = x.pa ∨ p = x.pb then 1 / 4 else if p = x.pg ∨ p = x.ph then 3 / 4
    else if p.1 ∈ x.toSwitch.I then 0 else 1
/-- The part `ζ` of a point. -/
def zeta (u : x.toSwitch.P' → ℝ) : {p // p ∉ x.special} → ℝ := fun p => u p.1
/-- The part `(α, β, γ, η)` of a point. -/
def alphaPart (u : x.toSwitch.P' → ℝ) : Fin 4 → ℝ := ![u x.pa, u x.pb, u x.pg, u x.ph]
lemma singleton_pa_mem : ({x.pa} : Finset x.toSwitch.P') ∈ x.toSwitch.lowBranches := by
  classical
  have eq_pa : ∀ p ∈ ({x.pa} : Finset x.toSwitch.P'), p = x.pa := fun _ hp => Finset.mem_singleton.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_, fun p hp r hr hne => ?_, fun p hp => ?_⟩
  · rw [eq_pa p (Finset.mem_coe.mp hp)]
    exact fun h => absurd (lt_of_le_of_lt h x.a_lt_q) (lt_irrefl _)
  · exact absurd ((eq_pa p (Finset.mem_coe.mp hp)).trans (eq_pa r (Finset.mem_coe.mp hr)).symm) hne
  · rw [eq_pa p hp]
    exact x.a_lt_q
lemma singleton_pb_mem : ({x.pb} : Finset x.toSwitch.P') ∈ x.toSwitch.lowBranches := by
  classical
  have eq_pb : ∀ p ∈ ({x.pb} : Finset x.toSwitch.P'), p = x.pb := fun _ hp => Finset.mem_singleton.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_, fun p hp r hr hne => ?_, fun p hp => ?_⟩
  · rw [eq_pb p (Finset.mem_coe.mp hp)]
    exact fun h => absurd (lt_of_le_of_lt h x.b_lt_q) (lt_irrefl _)
  · exact absurd ((eq_pb p (Finset.mem_coe.mp hp)).trans (eq_pb r (Finset.mem_coe.mp hr)).symm) hne
  · rw [eq_pb p hp]
    exact x.b_lt_q
/-- `λ_a(ζ)`: the largest sum of the coordinates other than `x_a` over the chains of `L` that contain `a`. -/
noncomputable def lamA (u : x.toSwitch.P' → ℝ) : ℝ := by
  classical
  exact (x.toSwitch.lowBranches.filter (fun K => x.pa ∈ K)).sup'
    ⟨{x.pa}, Finset.mem_filter.mpr ⟨x.singleton_pa_mem, Finset.mem_singleton_self _⟩⟩
    (fun K => x.toSwitch.chainSum (K.erase x.pa) u)
/-- `λ_b(ζ)`: the largest sum of the coordinates other than `x_b` over the chains of `L` that contain `b`. -/
noncomputable def lamB (u : x.toSwitch.P' → ℝ) : ℝ := by
  classical
  exact (x.toSwitch.lowBranches.filter (fun K => x.pb ∈ K)).sup'
    ⟨{x.pb}, Finset.mem_filter.mpr ⟨x.singleton_pb_mem, Finset.mem_singleton_self _⟩⟩
    (fun K => x.toSwitch.chainSum (K.erase x.pb) u)
/-- The product set `V₄ × V_ζ` of Lemma 4.5. -/
def N0 (V4 : Set (Fin 4 → ℝ)) (Vz : Set ({p // p ∉ x.special} → ℝ)) : Set (x.toSwitch.P' → ℝ) :=
  {u | x.alphaPart u ∈ V4 ∧ x.zeta u ∈ Vz}

end XSwitch

end HibiLi

namespace HibiLi

namespace Switch
variable {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
/-- The defining inequalities `0 ≤ g(u)` of `B`, in the order of the definition of `chainOrderPolytope`. -/
def ineqs : Set ((s.P' → ℝ) → ℝ) :=
  {g | (∃ p, p ∈ s.I' ∧ g = fun u => u p) ∨
       (∃ r, r ∉ s.I' ∧ g = fun u => u r) ∨
       (∃ r, r ∉ s.I' ∧ g = fun u => 1 - u r) ∨
       (∃ r r', r ∉ s.I' ∧ r' ∉ s.I' ∧ r ≤ r' ∧ g = fun u => u r' - u r) ∨
       (∃ r K, r ∉ s.I' ∧ ↑K ⊆ s.I' ∧ IsChainSet s.P' K ∧ (∀ p ∈ K, p < r) ∧
          g = fun u => u r - ∑ p ∈ K, u p) ∨
       (∃ K : Finset s.P', ↑K ⊆ s.I' ∧ IsChainSet s.P' K ∧ g = fun u => 1 - ∑ p ∈ K, u p)}

end Switch

namespace XSwitch
variable {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
/-- The point with `(α,β,γ,η) = (1/4,1/4,3/4,3/4)` and the given `ζ`. -/
noncomputable def withZeta (ζ : {p // p ∉ x.special} → ℝ) : x.toSwitch.P' → ℝ := by
  classical
  exact fun p => if hp : p ∈ x.special then x.u0 p else ζ ⟨p, hp⟩
/-- `Q_E` of Lemma 4.5(a): the points `ζ` that satisfy the defining inequalities of `B` that are tight at `u₀`. Those that are tight on all of `E` are taken as
equations. The other four coordinates are `(1/4,1/4,3/4,3/4)`. The tight inequalities do not depend on them. -/
def QEpaper (E : Set (x.toSwitch.P' → ℝ)) : Set ({p // p ∉ x.special} → ℝ) :=
  {ζ | ∀ g ∈ x.toSwitch.ineqs, g x.u0 = 0 →
    0 ≤ g (x.withZeta ζ) ∧ ((∀ u ∈ E, g u = 0) → g (x.withZeta ζ) = 0)}

end XSwitch

end HibiLi


universe u

namespace HibiLi.Paper
open HibiLi Polynomial Finset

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
  sorry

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
      fNum (orderPolytope Q) 1 = fNum (chainPolytope Q) 1 ∧ ¬ UnimodEquiv (orderPolytope Q) (chainPolytope Q)) := by
  sorry

/-- Theorem 1.2(a), Fourier's inequality `f_k(O(P)) ≤ f_k(C(P))` for every finite poset `P` and every `k`. -/
theorem fourier_thm_1_1 (P : Type u) [Fintype P] [PartialOrder P] (k : ℕ) :
    fNum (orderPolytope P) k ≤ fNum (chainPolytope P) k := by
  sorry

/-- Example 2.1. The face numbers in dimensions 0 to 5 are `8, 24, 34, 24, 8, 1` for `O(X)` and `8, 24, 35, 26, 9, 1` for `C(X)`. There are no faces of larger
dimension. The paper prints only the differences and the numbers of facets. -/
theorem ex_2_1 (k : ℕ) :
    fNum (orderPolytope XElem) k = [8, 24, 34, 24, 8, 1].getD k 0 ∧
    fNum (chainPolytope XElem) k = [8, 24, 35, 26, 9, 1].getD k 0 := by
  sorry

/-- Example 2.1, the facets. `X` has 2 minimal and 2 maximal elements, 4 cover relations, 5 elements and 4 maximal chains. `O(X)` has `2+2+4 = 8` facets and
`C(X)` has `5+4 = 9`. -/
theorem ex_2_1_facet_counts :
    {x : XElem | IsMin x}.ncard = 2 ∧ {x : XElem | IsMax x}.ncard = 2 ∧
    {p : XElem × XElem | p.1 ⋖ p.2}.ncard = 4 ∧ Fintype.card XElem = 5 ∧
    {K : Finset XElem | IsMaxChain (· ≤ ·) (K : Set XElem)}.ncard = 4 ∧
    fNum (orderPolytope XElem) 4 = 2 + 2 + 4 ∧ fNum (chainPolytope XElem) 4 = 5 + 4 := by
  sorry

/-- Example 2.1. `O(X)` and `C(X)` are not unimodularly equivalent. -/
theorem sec1_X_not_unimod : ¬ UnimodEquiv (orderPolytope XElem) (chainPolytope XElem) := by
  sorry

/-- Theorem 2.2 (Hibi and Li). `O(P)` and `C(P)` are unimodularly equivalent if and only if `P` does not contain `X`. That they are not equivalent if `P`
contains `X` is derived from Theorem 4.1. -/
theorem thm_2_2
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] :
    UnimodEquiv (orderPolytope P) (chainPolytope P) ↔ ¬ ContainsX P := by
  sorry

/-- Proposition 3.1. A point `x` lies in `O_I(P)` if and only if its part `u` without the coordinate of `q` lies in `B` and `L(u) ≤ x_q ≤ U(u)`. It lies in
`O_{I∪{q}}(P)` if and only if `u ∈ B` and `0 ≤ x_q ≤ U(u) - L(u)`. -/
theorem prop_3_1 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (x : P → ℝ) :
    (x ∈ chainOrderPolytope P s.I ↔
      (fun p : s.P' => x p.1) ∈ s.B ∧ s.L (fun p => x p.1) ≤ x s.q ∧ x s.q ≤ s.U (fun p => x p.1)) ∧
    (x ∈ chainOrderPolytope P (insert s.q s.I) ↔
      (fun p : s.P' => x p.1) ∈ s.B ∧ 0 ≤ x s.q ∧ x s.q ≤ s.U (fun p => x p.1) - s.L (fun p => x p.1)) := by
  sorry

/-- Lemma 3.2. `F_{O_{I∪{q}}(P)} - F_{O_I(P)} = F_B + F_R - F_S - F_T`, and this is the sum of the local terms `δ_E` over the finitely many nonempty faces `E`
of `B`. -/
theorem lemma_3_2 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) :
    {E | IsFace s.B E}.Finite ∧
    facePoly (chainOrderPolytope P (insert s.q s.I)) - facePoly (chainOrderPolytope P s.I) =
      facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT ∧
    facePoly s.B + cellPoly s.cellsR - cellPoly s.cellsS - cellPoly s.cellsT =
      ∑ᶠ (E : Set (s.P' → ℝ)) (_ : IsFace s.B E), s.delta E := by
  sorry

/-- Definition 3.3, the cells in it. For a face `E` of `B` and a point `u` in its relative interior, exactly one cell of `S|_E` and exactly one cell of `T|_E`
contains `u` in its relative interior. -/
theorem def_3_3_unique_cells {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (u : s.P' → ℝ) (hu : u ∈ intrinsicInterior ℝ E) :
    (∃! A, A ∈ s.restrict s.cellsS E ∧ u ∈ intrinsicInterior ℝ A) ∧
      (∃! D, D ∈ s.restrict s.cellsT E ∧ u ∈ intrinsicInterior ℝ D) := by
  sorry

/-- Proposition 3.4 (Fourier, arXiv:2609.23629v1, Proposition 5.2). For every switch the subdivisions `S` and `T` are transverse relative to the faces of `B`.
-/
theorem prop_3_4 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) : s.Transverse := by
  sorry

/-- Lemma 3.5(i), first part, for a transverse switch. Let `Y` be a cell of `S` or `T` with carrier `E` and `dim Y < dim E`. Then `R(Y)` is not empty, and its
cells have carrier `E`. -/
theorem lemma_3_5_i_cover {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (Y : Set (s.P' → ℝ)) (hY : Y ∈ s.cellsS ∨ Y ∈ s.cellsT) (hYE : IsCarrier s.B E Y) (hdim : adim Y < adim E) :
    (s.RR Y).Nonempty ∧ ∀ R ∈ s.RR Y, IsCarrier s.B E R := by
  sorry

/-- Lemma 3.5(i), second part, for a transverse switch. The sets `R(Y)` and `R(Y')` are disjoint for two such cells of the same dimension: two different ones of
`S`, two different ones of `T`, or one of `S` and one of `T`. -/
theorem lemma_3_5_i_disjoint {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (Y Y' : Set (s.P' → ℝ))
    (hYY' : (Y ∈ s.cellsS ∧ Y' ∈ s.cellsS ∧ Y ≠ Y') ∨ (Y ∈ s.cellsT ∧ Y' ∈ s.cellsT ∧ Y ≠ Y') ∨
      (Y ∈ s.cellsS ∧ Y' ∈ s.cellsT))
    (hYE : IsCarrier s.B E Y) (hY'E : IsCarrier s.B E Y') (hdim : adim Y = adim Y') (hlt : adim Y < adim E) :
    Disjoint (s.RR Y) (s.RR Y') := by
  sorry

/-- Lemma 3.5(ii), for a transverse switch and every face `E` of `B`. Each cell of `R|_E` of dimension `dim E` is the intersection of a cell of `S|_E` and a
cell of `T|_E` of this dimension for exactly one such pair, the two that contain it. The bipartite graph `G_E` is connected. -/
theorem lemma_3_5_ii {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P)
    (hT : s.Transverse) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) :
    (∀ R ∈ s.topCells s.cellsR E, ∃ S ∈ s.topCells s.cellsS E, ∃ T ∈ s.topCells s.cellsT E, R = S ∩ T ∧
      (∀ S' ∈ s.topCells s.cellsS E, R ⊆ S' → S' = S) ∧ (∀ T' ∈ s.topCells s.cellsT E, R ⊆ T' → T' = T)) ∧
    (s.graphG E).Connected := by
  sorry

/-- Lemma 3.5(iii), for a transverse switch. All coefficients `δ_{E,k}` are nonnegative. -/
theorem lemma_3_5_iii {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (hT : s.Transverse)
    (E : Set (s.P' → ℝ)) (hE : IsFace s.B E) (k : ℕ) : 0 ≤ s.deltaCoeff E k := by
  sorry

/-- Lemma 3.6, first part. The top cells of `S|_E` are the maximal convex subsets of `E` of dimension `dim E` on which `L` is affine. The same holds for `T|_E`
and `U`. -/
theorem lemma_3_6 {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (A : Set (s.P' → ℝ)) :
    (A ∈ s.topCells s.cellsS E ↔ A ⊆ E ∧ Convex ℝ A ∧ adim A = adim E ∧ AffineOn s.L A ∧
      ∀ D, A ⊆ D → D ⊆ E → Convex ℝ D → AffineOn s.L D → D = A) ∧
    (A ∈ s.topCells s.cellsT E ↔ A ⊆ E ∧ Convex ℝ A ∧ adim A = adim E ∧ AffineOn s.U A ∧
      ∀ D, A ⊆ D → D ⊆ E → Convex ℝ D → AffineOn s.U D → D = A) := by
  sorry

/-- Lemma 3.6, second part. Every convex subset of `E` of dimension `dim E` on which `L` is affine lies in a top cell of `S|_E`. The same holds for `U` and
`T|_E`. -/
theorem lemma_3_6_cover {P : Type*} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (D : Set (s.P' → ℝ)) (hDE : D ⊆ E) (hDc : Convex ℝ D) (hDdim : adim D = adim E) :
    (AffineOn s.L D → ∃ C ∈ s.topCells s.cellsS E, D ⊆ C) ∧
      (AffineOn s.U D → ∃ C ∈ s.topCells s.cellsT E, D ⊆ C) := by
  sorry

/-- Proposition 3.7. One switch does not lower any face number: `f_k(O_I(P)) ≤ f_k(O_{I∪{q}}(P))` for every `k`. -/
theorem prop_3_7 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (k : ℕ) :
    fNum (chainOrderPolytope P s.I) k ≤ fNum (chainOrderPolytope P (insert s.q s.I)) k := by
  sorry

/-- Theorem 4.1, the bound. If a poset `P` with `n` elements contains `X`, then `F_{C(P)} - F_{O(P)} ≥ t²(1+t)^(n-3)`, coefficient by coefficient. -/
theorem thm_4_1 (P : Type u) [Fintype P] [PartialOrder P] (hX : ContainsX P) (k : ℕ) :
    (gapPoly (Fintype.card P)).coeff k ≤ (fNum (chainPolytope P) k : ℤ) - fNum (orderPolytope P) k := by
  sorry

/-- Theorem 4.1 as in the abstract. If a poset `P` with `n` elements contains `X` and `2 ≤ k ≤ n-1`, then `C(P)` has at least `binom(n-3, k-2)` more faces of
dimension `k` than `O(P)`. -/
theorem thm_4_1_binom
    (P : Type u) [Fintype P] [PartialOrder P] (hX : ContainsX P) (k : ℕ) (hk2 : 2 ≤ k)
    (_hkn : k ≤ Fintype.card P - 1) :
    fNum (orderPolytope P) k + Nat.choose (Fintype.card P - 3) (k - 2) ≤ fNum (chainPolytope P) k := by
  sorry

/-- Theorem 4.1, sharpness. For every `n ≥ 5` some poset with `n` elements that contains `X` attains equality in all dimensions at once. -/
theorem thm_4_1_sharp (n : ℕ) (hn : 5 ≤ n) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P), Fintype.card P = n ∧ ContainsX P ∧
      ∀ k, (fNum (chainPolytope P) k : ℤ) - fNum (orderPolytope P) k = (gapPoly n).coeff k := by
  sorry

/-- Lemma 4.2. If the crossing hypothesis holds at some point `w` of a face `E` of `B`, then `δ_E(t) ≥ t^(e-2)(1+t)²` coefficient by coefficient, with `e = dim
E`. -/
theorem lemma_4_2 {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ))
    (hE : IsFace s.B E) (w : s.P' → ℝ) (hw : CrossingAt s E w) (k : ℕ) :
    (X ^ (adim E - 2) * (1 + X) ^ 2 : ℤ[X]).coeff k ≤ (s.delta E).coeff k := by
  sorry

/-- Lemma 4.3. For the element `q` of Section 4.2: `q` has at least two upper covers, any two different ones are incomparable, the set `I` of all elements that
are not `≥ q` is an order ideal, `q` is minimal in its complement, and `a, b ∈ I` with `a, b < q`. -/
theorem lemma_4_3 {P : Type*} [Fintype P] [PartialOrder P] {a b c g h q : P} (hX : IsXCopy a b c g h)
    (hcq : c ≤ q) (hq : ¬ IsChain (· ≤ ·) (Set.Ioi q)) (hmax : ∀ r, q < r → IsChain (· ≤ ·) (Set.Ioi r)) :
    (∃ g' h', q ⋖ g' ∧ q ⋖ h' ∧ g' ≠ h' ∧ ¬ g' ≤ h' ∧ ¬ h' ≤ g') ∧
    (∀ g' h', q ⋖ g' → q ⋖ h' → g' ≠ h' → ¬ g' ≤ h' ∧ ¬ h' ≤ g') ∧
    IsLowerSet (Set.Ici q)ᶜ ∧ (∀ p, p < q → p ∈ (Set.Ici q)ᶜ) ∧
    a ∈ (Set.Ici q)ᶜ ∧ b ∈ (Set.Ici q)ᶜ ∧ a < q ∧ b < q := by
  sorry

/-- Lemma 4.4. `E₀` is a face of `B` of dimension 4. It is given by the fixed values of the other coordinates and by `α, β ≥ 0`, `max(α,β) ≤ min(γ,η)` and `γ, η
≤ 1`. -/
theorem lemma_4_4 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P)
    (pa pb pg ph : x.toSwitch.P') (hpa : pa.1 = x.a) (hpb : pb.1 = x.b) (hpg : pg.1 = x.g')
    (hph : ph.1 = x.h') :
    IsFace x.toSwitch.B x.E0 ∧ adim x.E0 = 4 ∧
    x.E0 = {u | (∀ p : x.toSwitch.P', p.1 ∈ x.toSwitch.I → p.1 ≠ x.a → p.1 ≠ x.b → u p = 0) ∧
               (∀ r : x.toSwitch.P', r.1 ∉ x.toSwitch.I → r.1 ≠ x.g' → r.1 ≠ x.h' → u r = 1) ∧
               0 ≤ u pa ∧ 0 ≤ u pb ∧ max (u pa) (u pb) ≤ min (u pg) (u ph) ∧ u pg ≤ 1 ∧ u ph ≤ 1} := by
  sorry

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
        x.toSwitch.L u = max (u x.pa + x.lamA u) (u x.pb + x.lamB u) ∧ x.toSwitch.U u = min (u x.pg) (u x.ph)) := by
  sorry

/-- Lemma 4.6. For every face `E ⊇ E₀` of `B` the hypothesis of Lemma 4.2 holds at some point `w` of the relative interior of `E`. -/
theorem lemma_4_6 {P : Type*} [Fintype P] [PartialOrder P] (x : XSwitch P) (E : Set (x.toSwitch.P' → ℝ))
    (hE : IsFace x.toSwitch.B E) (hE0 : x.E0 ⊆ E) : ∃ w, CrossingAt x.toSwitch E w := by
  sorry

/-- Lemma 4.7. A nonempty face `E` of a polytope `B` lies in at least `binom(dim B - dim E, j)` faces of dimension `dim E + j`, for `0 ≤ j ≤ dim B - dim E`. -/
theorem lemma_4_7 {ι : Type*} [Fintype ι] (B : Set (ι → ℝ)) (hB : IsPolytope B) (E : Set (ι → ℝ))
    (hE : IsFace B E) (j : ℕ) (hj : j ≤ adim B - adim E) :
    Nat.choose (adim B - adim E) j ≤ {G | IsFace B G ∧ E ⊆ G ∧ adim G = adim E + j}.ncard := by
  sorry

/-- Proposition 5.1. `F_{C(X)} - F_{O(X)} = t² + 2t³ + t⁴`. -/
theorem prop_5_1 :
    facePoly (chainPolytope XElem) - facePoly (orderPolytope XElem) = X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  sorry

/-- Proposition 5.2. For every `n = m+5 ≥ 5` the poset `P_n` has `n` elements, contains `X`, and satisfies `F_{C(P_n)} - F_{O(P_n)} = t²(1+t)^(n-3)`. -/
theorem prop_5_2 (m : ℕ) :
    Fintype.card (sharpFamily m) = m + 5 ∧ ContainsX (sharpFamily m) ∧
    facePoly (chainPolytope (sharpFamily m)) - facePoly (orderPolytope (sharpFamily m)) = gapPoly (m + 5) := by
  sorry

/-- Corollary 5.3. For a poset `P` with `n` elements and `2 ≤ k ≤ n-1` the following are equivalent: `f_k(O(P)) = f_k(C(P))`, `P` does not contain `X`, and
`O(P)` and `C(P)` are unimodularly equivalent. -/
theorem cor_5_3
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] (k : ℕ) (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card P - 1) :
    (fNum (orderPolytope P) k = fNum (chainPolytope P) k ↔ ¬ ContainsX P) ∧
    (¬ ContainsX P ↔ UnimodEquiv (orderPolytope P) (chainPolytope P)) := by
  sorry

end HibiLi.Paper
