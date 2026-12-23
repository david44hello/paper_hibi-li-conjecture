/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HibiLi.Polytope.Transitivity
public import HibiLi.Polytope.FiniteFaces
public import HibiLi.Polytope.Affine
public import HibiLi.Proofs.V450Rows

@[expose] public section

/-! # The two subdivisions of a switch are transverse

Proposition 3.4 of the paper, which is Proposition 5.2 of Fourier (arXiv:2609.23629v1). Let `x` lie in the relative interior of a face `E`
of `B`. If `L x = U x`, both subdivisions of `E` have only the cell `E` at `x`. If `L x < U x`, points of `B` near `x` are clipped at a height
between `L x` and `U x`. This splits every direction of `E` into one along the cell of `S` and one along the cell of `T`. -/

namespace HibiLi.Proofs

open Classical

universe u

private theorem mem_of_intrinsicInterior
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Set W} {x : W} (hx : x ∈ intrinsicInterior ℝ Q) : x ∈ Q := by
  exact intrinsicInterior_subset hx

/-- An exposed face containing a relative-interior point is the whole body. -/
private theorem face_eq_of_mem_intrinsicInterior
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q F : Set W} {x : W}
    (hF : IsFace Q F) (hxF : x ∈ F)
    (hxQ : x ∈ intrinsicInterior ℝ Q) : F = Q := by
  have hfunctional :
      ∃ l : StrongDual ℝ W,
        F = {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} :=
    hF.2 hF.1
  obtain ⟨l, hl⟩ := hfunctional
  have hmax : ∀ y ∈ Q, l y ≤ l x := by
    have hx' : x ∈ {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} := by
      rw [← hl]
      exact hxF
    exact hx'.2
  have hflat : ∀ y ∈ Q, l y = l x :=
    linear_eq_of_intrinsicInterior_max hxQ l hmax
  refine Set.Subset.antisymm hF.subset ?_
  intro y hy
  rw [hl]
  refine ⟨hy, ?_⟩
  intro z hz
  exact le_of_eq ((hflat z hz).trans (hflat y hy).symm)

/-- Every member of a restricted family is contained in the restricting set. -/
private theorem restriction_subset
    {P : Type u} [Fintype P] [PartialOrder P] {s : Switch P}
    {family : Set (Set (s.P' → ℝ))}
    {E C : Set (s.P' → ℝ)}
    (hC : C ∈ s.restrict family E) : C ⊆ E := by
  rcases hC with ⟨_, A, _, hCA⟩
  intro z hz
  rw [hCA] at hz
  exact hz.2

/-- The defining chain inequalities of `B` imply `L ≤ U`. -/
private theorem base_L_le_U
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) {x : s.P' → ℝ} (hx : x ∈ s.B) :
    s.L x ≤ s.U x := by
  classical
  have hbranch :
      ∀ K ∈ s.lowBranches, ∀ j ∈ s.upBranches,
        s.chainSum K x ≤ s.upVal j x := by
    intro K hK j hj
    have hK' :
        (↑K ⊆ s.I') ∧ IsChainSet s.P' K ∧
          ∀ p ∈ K, p.1 < s.q :=
      (Finset.mem_filter.mp hK).2
    change j ∈ insert none
      ((Finset.univ.filter (fun r : s.P' => s.q < r.1)).image some) at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hx.2.2.2.2 K hK'.1 hK'.2.1
    · rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have hqr : s.q < r.1 := (Finset.mem_filter.mp hr).2
      have hrI : r ∉ s.I' := by
        intro hrI
        exact s.q_notMem (s.isLowerSet (le_of_lt hqr) hrI)
      apply hx.2.2.2.1 r hrI K hK'.1 hK'.2.1
      intro p hp
      change p.1 < r.1
      exact lt_trans (hK'.2.2 p hp) hqr
  simp only [Switch.L, Switch.U, Finset.sup'_le_iff, Finset.le_inf'_iff]
  intro j hj K hK
  exact hbranch K hK j hj

/-- The case `L x = U x`: both cells are `E` itself. -/
private theorem transverse_equal_at
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (x : s.P' → ℝ) (hx : x ∈ intrinsicInterior ℝ E)
    (hLU : s.L x = s.U x)
    (A : Set (s.P' → ℝ)) (hA : A ∈ s.restrict s.cellsS E)
    (D : Set (s.P' → ℝ)) (hD : D ∈ s.restrict s.cellsT E)
    (hxA : x ∈ intrinsicInterior ℝ A)
    (hxD : x ∈ intrinsicInterior ℝ D) :
    adim (A ∩ D) + adim E = adim A + adim D := by
  obtain ⟨_, _, _, hS, hT⟩ :=
    V450.transverse_equal_case_proved s E hE x hx hLU
  have hFA : IsFace E A := by
    rw [hS] at hA
    exact hA
  have hFD : IsFace E D := by
    rw [hT] at hD
    exact hD
  have hAE : A = E :=
    face_eq_of_mem_intrinsicInterior hFA (mem_of_intrinsicInterior hxA) hx
  have hDE : D = E :=
    face_eq_of_mem_intrinsicInterior hFD (mem_of_intrinsicInterior hxD) hx
  rw [hAE, hDE]
  simp only [Set.inter_self]

/-- The dimension formula, from the sum and the intersection of the direction spaces. -/
private theorem dimension_formula_of_spans
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    {A D E : Set W}
    (hsup : vectorSpan ℝ A ⊔ vectorSpan ℝ D = vectorSpan ℝ E)
    (hinf :
      vectorSpan ℝ (A ∩ D) = vectorSpan ℝ A ⊓ vectorSpan ℝ D) :
    adim (A ∩ D) + adim E = adim A + adim D := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ A) (vectorSpan ℝ D)
  unfold adim
  rw [hinf, ← hsup]
  omega

/-- A two-sided move in the body through a point of a face is a direction
of that face. -/
private theorem direction_mem_vectorSpan_of_face
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q F : Set W} {x δ : W} {t : ℝ}
    (hF : IsFace Q F) (hxF : x ∈ F) (ht : 0 < t)
    (hplus : x + t • δ ∈ Q) (hminus : x - t • δ ∈ Q) :
    δ ∈ vectorSpan ℝ F := by
  have hfunctional :
      ∃ l : StrongDual ℝ W,
        F = {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} :=
    hF.2 hF.1
  obtain ⟨l, hl⟩ := hfunctional
  have hxmax : ∀ y ∈ Q, l y ≤ l x := by
    have hx' : x ∈ {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} := by
      rw [← hl]
      exact hxF
    exact hx'.2
  have hprod : t * l δ = 0 := by
    have hp := hxmax _ hplus
    have hm := hxmax _ hminus
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at hp hm
    linarith
  have hzero : l δ = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht)
  have hvalue : l (x + t • δ) = l x := by
    simp only [map_add, map_smul, hzero, smul_zero, add_zero]
  have hxplusF : x + t • δ ∈ F := by
    rw [hl]
    refine ⟨hplus, ?_⟩
    intro y hy
    rw [hvalue]
    exact hxmax y hy
  have hscaled : t • δ ∈ vectorSpan ℝ F := by
    simpa only [vsub_eq_sub, add_sub_cancel_left] using
      (vsub_mem_vectorSpan ℝ hxplusF hxF)
  have hrescaled := (vectorSpan ℝ F).smul_mem t⁻¹ hscaled
  simpa [smul_smul, ne_of_gt ht] using hrescaled

/-- The same for a direction of `E` at a point of its relative interior, if the line stays in the body `Q` near this point. -/
private theorem direction_mem_vectorSpan_of_local_line
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q F E : Set W} {x δ : W}
    (hF : IsFace Q F) (hxF : x ∈ F)
    (hxE : x ∈ intrinsicInterior ℝ E)
    (hδ : δ ∈ vectorSpan ℝ E)
    (hline : ∀ t : ℝ, x + t • δ ∈ E → x + t • δ ∈ Q) :
    δ ∈ vectorSpan ℝ F := by
  obtain ⟨ε, hε, hball⟩ :=
    L42.exists_ball hxE (self_mem_nhdsWithin : E ∈ nhdsWithin x E)
  obtain ⟨t, ht, _, htε⟩ := L42.exists_small hε (norm_nonneg δ)
  have hscaled : t • δ ∈ vectorSpan ℝ E :=
    (vectorSpan ℝ E).smul_mem t hδ
  have hnorm : ‖t • δ‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htε
  have hplusE : x + t • δ ∈ E := hball _ hscaled hnorm
  have hminusE : x - t • δ ∈ E := by
    have hm := hball (-(t • δ)) ((vectorSpan ℝ E).neg_mem hscaled)
      (by simpa only [norm_neg] using hnorm)
    simpa only [sub_eq_add_neg] using hm
  refine direction_mem_vectorSpan_of_face hF hxF ht (hline t hplusE) ?_
  have hm : x + (-t) • δ ∈ E := by
    simpa only [neg_smul, sub_eq_add_neg] using hminusE
  simpa only [neg_smul, sub_eq_add_neg] using hline (-t) hm

/-- Lower branches depend only on coordinates strictly below `q`. -/
private theorem chainSum_eq_of_agree_below
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) {x y : s.P' → ℝ}
    (hxy : ∀ p : s.P', p.1 < s.q → y p = x p)
    (K : Finset s.P') (hK : K ∈ s.lowBranches) :
    s.chainSum K y = s.chainSum K x := by
  classical
  have hK' :
      (↑K ⊆ s.I') ∧ IsChainSet s.P' K ∧
        ∀ p ∈ K, p.1 < s.q :=
    (Finset.mem_filter.mp hK).2
  unfold Switch.chainSum
  apply Finset.sum_congr rfl
  intro p hp
  exact hxy p (hK'.2.2 p hp)

/-- The lower envelope depends only on coordinates strictly below `q`. -/
private theorem L_eq_of_agree_below
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) {x y : s.P' → ℝ}
    (hxy : ∀ p : s.P', p.1 < s.q → y p = x p) :
    s.L y = s.L x := by
  classical
  apply le_antisymm
  · simp only [Switch.L, Finset.sup'_le_iff]
    intro K hK
    rw [chainSum_eq_of_agree_below s hxy K hK]
    exact chainSum_le_L s hK x
  · simp only [Switch.L, Finset.sup'_le_iff]
    intro K hK
    rw [← chainSum_eq_of_agree_below s hxy K hK]
    exact chainSum_le_L s hK y

/-- Upper branches depend only on coordinates strictly above `q`. -/
private theorem upVal_eq_of_agree_above
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) {x y : s.P' → ℝ}
    (hxy : ∀ r : s.P', s.q < r.1 → y r = x r)
    (j : Option s.P') (hj : j ∈ s.upBranches) :
    s.upVal j y = s.upVal j x := by
  rcases mem_upBranches s hj with rfl | ⟨r, hr, rfl⟩
  · rfl
  · exact hxy r hr

/-- The upper envelope depends only on coordinates strictly above `q`. -/
private theorem U_eq_of_agree_above
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) {x y : s.P' → ℝ}
    (hxy : ∀ r : s.P', s.q < r.1 → y r = x r) :
    s.U y = s.U x := by
  classical
  apply le_antisymm
  · simp only [Switch.U, Finset.le_inf'_iff]
    intro j hj
    rw [← upVal_eq_of_agree_above s hxy j hj]
    exact U_le_upVal s hj y
  · simp only [Switch.U, Finset.le_inf'_iff]
    intro j hj
    rw [upVal_eq_of_agree_above s hxy j hj]
    exact U_le_upVal s hj x

/-- An `E`-direction vanishing below `q` belongs to the direction space of
every cell of `S` through `x`. -/
private theorem direction_mem_lower_cell
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (x : s.P' → ℝ) (hx : x ∈ intrinsicInterior ℝ E)
    (A : Set (s.P' → ℝ)) (hA : A ∈ s.restrict s.cellsS E)
    (hxA : x ∈ A)
    (δ : s.P' → ℝ) (hδ : δ ∈ vectorSpan ℝ E)
    (hzero : ∀ p : s.P', p.1 < s.q → δ p = 0) :
    δ ∈ vectorSpan ℝ A := by
  have hcell : A ∈ s.cellsS := s.restrict_cellsS_subset hE hA
  obtain ⟨K, hK, _, hface⟩ := hcell
  have hxdom : x ∈ s.domL K := hface.subset hxA
  refine direction_mem_vectorSpan_of_local_line hface hxA hx hδ ?_
  intro t ht
  have hagree :
      ∀ p : s.P', p.1 < s.q → (x + t • δ) p = x p := by
    intro p hp
    simp only [Pi.add_apply, Pi.smul_apply, hzero p hp, smul_zero, add_zero]
  refine ⟨hE.subset ht, ?_⟩
  calc
    s.L (x + t • δ) = s.L x := L_eq_of_agree_below s hagree
    _ = s.chainSum K x := hxdom.2
    _ = s.chainSum K (x + t • δ) :=
      (chainSum_eq_of_agree_below s hagree K hK).symm

/-- An `E`-direction vanishing above `q` belongs to the direction space of
every cell of `T` through `x`. -/
private theorem direction_mem_upper_cell
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (x : s.P' → ℝ) (hx : x ∈ intrinsicInterior ℝ E)
    (D : Set (s.P' → ℝ)) (hD : D ∈ s.restrict s.cellsT E)
    (hxD : x ∈ D)
    (δ : s.P' → ℝ) (hδ : δ ∈ vectorSpan ℝ E)
    (hzero : ∀ r : s.P', s.q < r.1 → δ r = 0) :
    δ ∈ vectorSpan ℝ D := by
  have hcell : D ∈ s.cellsT := s.restrict_cellsT_subset hE hD
  obtain ⟨j, hj, _, hface⟩ := hcell
  have hxdom : x ∈ s.domU j := hface.subset hxD
  refine direction_mem_vectorSpan_of_local_line hface hxD hx hδ ?_
  intro t ht
  have hagree :
      ∀ r : s.P', s.q < r.1 → (x + t • δ) r = x r := by
    intro r hr
    simp only [Pi.add_apply, Pi.smul_apply, hzero r hr, smul_zero, add_zero]
  refine ⟨hE.subset ht, ?_⟩
  calc
    s.U (x + t • δ) = s.U x := U_eq_of_agree_above s hagree
    _ = s.upVal j x := hxdom.2
    _ = s.upVal j (x + t • δ) :=
      (upVal_eq_of_agree_above s hagree j hj).symm

/-- Common relative interior makes the direction space of the intersection
equal to the intersection of direction spaces. -/
private theorem vectorSpan_inter_of_common_intrinsicInterior
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A D : Set W} {x : W}
    (hxA : x ∈ intrinsicInterior ℝ A)
    (hxD : x ∈ intrinsicInterior ℝ D) :
    vectorSpan ℝ (A ∩ D) = vectorSpan ℝ A ⊓ vectorSpan ℝ D := by
  obtain ⟨εA, hεA, hballA⟩ :=
    L42.exists_ball hxA (self_mem_nhdsWithin : A ∈ nhdsWithin x A)
  obtain ⟨εD, hεD, hballD⟩ :=
    L42.exists_ball hxD (self_mem_nhdsWithin : D ∈ nhdsWithin x D)
  have hlocal : L42.Local A A x (min εA εD) := by
    refine ⟨lt_min hεA hεD, ?_⟩
    intro v hv hvε
    exact hballA v hv (lt_of_lt_of_le hvε (min_le_left _ _))
  apply L42.Local.span_eq_of_ball hlocal
  · intro v hv hvε
    exact ⟨hballA v hv.1 (lt_of_lt_of_le hvε (min_le_left _ _)),
      hballD v hv.2 (lt_of_lt_of_le hvε (min_le_right _ _))⟩
  · exact le_inf (vectorSpan_mono ℝ Set.inter_subset_left)
      (vectorSpan_mono ℝ Set.inter_subset_right)

/-- A finite conjunction of open conditions is open. -/
private theorem isOpen_finset_all
    {W : Type*} [TopologicalSpace W] {ι : Type*}
    (indices : Finset ι) (predicate : ι → W → Prop)
    (opened : ∀ i ∈ indices, IsOpen {w | predicate i w}) :
    IsOpen {w | ∀ i ∈ indices, predicate i w} := by
  classical
  revert opened
  induction indices using Finset.induction_on with
  | empty =>
      intro opened
      simpa using (isOpen_univ : IsOpen (Set.univ : Set W))
  | @insert i indices hi ih =>
      intro opened
      have hrest : IsOpen {w | ∀ j ∈ indices, predicate j w} :=
        ih (fun j hj => opened j (Finset.mem_insert_of_mem hj))
      have heq :
          {w : W | ∀ j ∈ insert i indices, predicate j w} =
            {w | predicate i w} ∩ {w | ∀ j ∈ indices, predicate j w} := by
        ext w
        simp
      rw [heq]
      exact (opened i (Finset.mem_insert_self _ _)).inter hrest

/-- A component of a proper convex combination belonging to an exposed
face also belongs to that face. -/
private theorem face_contains_convex_component
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q F : Set W} {x a b : W} {c : ℝ}
    (hF : IsFace Q F) (hxF : x ∈ F)
    (hc : 0 < c) (hc1 : c < 1)
    (ha : a ∈ Q) (hb : b ∈ Q)
    (hcomb : x = c • a + (1 - c) • b) :
    a ∈ F := by
  have hfunctional :
      ∃ l : StrongDual ℝ W,
        F = {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} :=
    hF.2 hF.1
  obtain ⟨l, hl⟩ := hfunctional
  have hxmax : ∀ y ∈ Q, l y ≤ l x := by
    have hx' : x ∈ {z ∈ Q | ∀ y ∈ Q, l y ≤ l z} := by
      rw [← hl]
      exact hxF
    exact hx'.2
  have ha_le : l a ≤ l x := hxmax a ha
  have hb_le : l b ≤ l x := hxmax b hb
  have hvalue : l x = c * l a + (1 - c) * l b := by
    rw [hcomb]
    simp only [map_add, map_smul, smul_eq_mul]
  have hprod : c * (l x - l a) = 0 := by
    have hpa := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr ha_le)
    have hpb := mul_nonneg
      (sub_nonneg.mpr (le_of_lt hc1)) (sub_nonneg.mpr hb_le)
    nlinarith [hvalue]
  have hzero : l x - l a = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hc)
  have hflat : l a = l x := (sub_eq_zero.mp hzero).symm
  rw [hl]
  refine ⟨ha, ?_⟩
  intro y hy
  rw [hflat]
  exact hxmax y hy

/-- The two parts of a clipped point, scaled to the body, lie in every face that contains the point. -/
private theorem normalized_clipping_mem_face
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q F : Set W} {y z : W} {h : ℝ}
    (hF : IsFace Q F) (hy : y ∈ F)
    (h0 : 0 < h) (h1 : h < 1)
    (hz : h⁻¹ • z ∈ Q)
    (hw : (1 - h)⁻¹ • (y - z) ∈ Q) :
    h⁻¹ • z ∈ F := by
  apply face_contains_convex_component hF hy h0 h1 hz hw
  have hsub : 1 - h ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  calc
    y = z + (y - z) := by abel
    _ = h • (h⁻¹ • z) +
        (1 - h) • ((1 - h)⁻¹ • (y - z)) := by
      simp [smul_smul, ne_of_gt h0, hsub]

/-- A nonempty finite chain has a greatest element. -/
private theorem chain_has_greatest
    {α : Type*} [Fintype α] [PartialOrder α]
    (K : Finset α) (hK : IsChainSet α K) (hne : K.Nonempty) :
    ∃ r ∈ K, ∀ p ∈ K, p ≤ r := by
  classical
  revert hK hne
  induction K using Finset.induction_on with
  | empty =>
      intro hK hne
      simp at hne
  | @insert r K hr ih =>
      intro hK hne
      by_cases hneK : K.Nonempty
      · have hchainK : IsChainSet α K := by
          intro a ha b hb hab
          exact hK (Finset.mem_insert_of_mem ha)
            (Finset.mem_insert_of_mem hb) hab
        obtain ⟨p, hp, hgreat⟩ := ih hchainK hneK
        have hrp : r ≠ p := by
          intro heq
          subst p
          exact hr hp
        have hcomp : r ≤ p ∨ p ≤ r :=
          hK (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hp) hrp
        rcases hcomp with hrp | hpr
        · refine ⟨p, Finset.mem_insert_of_mem hp, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hrp
          · exact hgreat z hz
        · refine ⟨r, Finset.mem_insert_self _ _, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact le_rfl
          · exact le_trans (hgreat z hz) hpr
      · refine ⟨r, Finset.mem_insert_self _ _, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact le_rfl
        · exact False.elim (hneK ⟨z, hz⟩)

/-- Ordered intervals along a chain have total length bounded by their
common upper bound. The lower endpoints need only be nonnegative. -/
private theorem chain_sum_interval_le
    {α : Type*} [Fintype α] [PartialOrder α]
    (K : Finset α) (hK : IsChainSet α K)
    (a b : α → ℝ)
    (ha : ∀ p ∈ K, 0 ≤ a p)
    (hsep : ∀ p ∈ K, ∀ r ∈ K, p < r → b p ≤ a r)
    (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ p ∈ K, b p ≤ c) :
    ∑ p ∈ K, (b p - a p) ≤ c := by
  classical
  revert hK ha hsep c
  refine Finset.strongInductionOn K ?_
  intro K ih hK ha hsep c hc hb
  by_cases hne : K.Nonempty
  · obtain ⟨r, hr, hgreat⟩ := chain_has_greatest K hK hne
    have hsub : ∀ p ∈ K.erase r, p ∈ K := by
      intro p hp
      exact (Finset.mem_erase.mp hp).2
    have hchain : IsChainSet α (K.erase r) := by
      intro p hp q hq hpq
      exact hK (hsub p hp) (hsub q hq) hpq
    have hbound : ∀ p ∈ K.erase r, b p ≤ a r := by
      intro p hp
      have hpr : p ≠ r := (Finset.mem_erase.mp hp).1
      exact hsep p (hsub p hp) r hr
        (lt_of_le_of_ne (hgreat p (hsub p hp)) hpr)
    have hsum : ∑ p ∈ K.erase r, (b p - a p) ≤ a r :=
      ih (K.erase r) (Finset.erase_ssubset hr) hchain
        (fun p hp => ha p (hsub p hp))
        (fun p hp q hq hpq => hsep p (hsub p hp) q (hsub q hq) hpq)
        (a r) (ha r hr) hbound
    have hsplit :
        (∑ p ∈ K.erase r, (b p - a p)) + (b r - a r) =
          ∑ p ∈ K, (b p - a p) :=
      Finset.sum_erase_add _ _ hr
    linarith [hb r hr]
  · have hzero : K = ∅ := by
      ext p
      simp [show p ∉ K from fun hp => hne ⟨p, hp⟩]
    subst K
    simpa using hc

/-- A system of ordered intervals in `[0,c]`, together with compatible
order coordinates, gives a point of the scaled base polytope. -/
private theorem normalized_interval_mem_base
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (a b w : s.P' → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ p ∈ s.I', 0 ≤ a p)
    (hab : ∀ p ∈ s.I', a p ≤ b p)
    (hb : ∀ p ∈ s.I', b p ≤ c)
    (hsep : ∀ p ∈ s.I', ∀ r ∈ s.I', p < r → b p ≤ a r)
    (hcross : ∀ p ∈ s.I', ∀ r ∉ s.I', p < r → b p ≤ w r)
    (hw : ∀ r ∉ s.I', 0 ≤ w r ∧ w r ≤ c)
    (hmono : ∀ r r', r ∉ s.I' → r' ∉ s.I' → r ≤ r' → w r ≤ w r') :
    c⁻¹ • (fun p => if p ∈ s.I' then b p - a p else w p) ∈ s.B := by
  classical
  let z : s.P' → ℝ := fun p => if p ∈ s.I' then b p - a p else w p
  change c⁻¹ • z ∈ chainOrderPolytope s.P' s.I'
  have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hsum (K : Finset s.P') (hKI : (↑K : Set s.P') ⊆ s.I') :
      (∑ p ∈ K, (c⁻¹ • z) p) =
        c⁻¹ * ∑ p ∈ K, (b p - a p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Pi.smul_apply, smul_eq_mul, z, if_pos (hKI hp)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change 0 ≤ c⁻¹ * z p
    have hz : z p = b p - a p := by simp only [z, if_pos hp]
    rw [hz]
    exact mul_nonneg hinv (sub_nonneg.mpr (hab p hp))
  · intro r hr
    change 0 ≤ c⁻¹ * z r ∧ c⁻¹ * z r ≤ 1
    have hz : z r = w r := by simp only [z, if_neg hr]
    rw [hz]
    constructor
    · exact mul_nonneg hinv (hw r hr).1
    · calc
        c⁻¹ * w r ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left (hw r hr).2 hinv
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hc)
  · intro r r' hr hr' hrr'
    change c⁻¹ * z r ≤ c⁻¹ * z r'
    have hz : z r = w r := by simp only [z, if_neg hr]
    have hz' : z r' = w r' := by simp only [z, if_neg hr']
    rw [hz, hz']
    exact mul_le_mul_of_nonneg_left (hmono r r' hr hr' hrr') hinv
  · intro r hr K hKI hK hpr
    rw [hsum K hKI]
    change c⁻¹ * _ ≤ c⁻¹ * z r
    have hz : z r = w r := by simp only [z, if_neg hr]
    rw [hz]
    apply mul_le_mul_of_nonneg_left _ hinv
    exact chain_sum_interval_le K hK a b
      (fun p hp => ha p (hKI hp))
      (fun p hp q hq hpq => hsep p (hKI hp) q (hKI hq) hpq)
      (w r) (hw r hr).1
      (fun p hp => hcross p (hKI hp) r hr (hpr p hp))
  · intro K hKI hK
    rw [hsum K hKI]
    have hbound : ∑ p ∈ K, (b p - a p) ≤ c :=
      chain_sum_interval_le K hK a b
        (fun p hp => ha p (hKI hp))
        (fun p hp q hq hpq => hsep p (hKI hp) q (hKI hq) hpq)
        c hc.le (fun p hp => hb p (hKI hp))
    calc
      c⁻¹ * ∑ p ∈ K, (b p - a p) ≤ c⁻¹ * c :=
        mul_le_mul_of_nonneg_left hbound hinv
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hc)

/-- The scalar identity relating the two clipping functions. -/
private theorem sub_min_eq_positive_part (a h : ℝ) :
    a - min a h = max (a - h) 0 := by
  rcases le_total a h with hah | hha
  · rw [min_eq_left hah, max_eq_right (sub_nonpos.mpr hah)]
    ring
  · rw [min_eq_right hha, max_eq_left (sub_nonneg.mpr hha)]

/-- The intervals behind a point of `B`.

For a chain coordinate `p`, `[m p, v p]` has length `y p`.
These intervals are ordered along chains. Their endpoints lie below each
applicable order coordinate, and endpoints below `q` are bounded by `L y`.

The construction takes `m p` to be the maximum sum over chains
in `I'` strictly below `p`, and `v p = m p + y p`. -/
private theorem base_interval_representation
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (y : s.P' → ℝ) (hy : y ∈ s.B) :
    ∃ m v : s.P' → ℝ,
      (∀ p ∈ s.I',
        0 ≤ m p ∧ m p ≤ v p ∧ v p ≤ 1 ∧ y p = v p - m p) ∧
      (∀ p ∈ s.I', ∀ r ∈ s.I', p < r → v p ≤ m r) ∧
      (∀ p ∈ s.I', ∀ r ∉ s.I', p < r → v p ≤ y r) ∧
      ∀ p : s.P', p.1 < s.q → v p ≤ s.L y := by
  classical
  let chains : s.P' → Finset (Finset s.P') := fun p =>
    Finset.univ.filter (fun K =>
      (↑K ⊆ s.I') ∧ IsChainSet s.P' K ∧ ∀ r ∈ K, r < p)
  have hempty (p : s.P') : (∅ : Finset s.P') ∈ chains p := by
    simp [chains, IsChainSet]
  have hne (p : s.P') : (chains p).Nonempty := ⟨∅, hempty p⟩
  let m : s.P' → ℝ := fun p =>
    (chains p).sup' (hne p) (fun K => s.chainSum K y)
  let v : s.P' → ℝ := fun p => m p + y p

  have hparts (p : s.P') (K : Finset s.P') (hK : K ∈ chains p) :
      (↑K ⊆ s.I') ∧ IsChainSet s.P' K ∧ ∀ r ∈ K, r < p :=
    (Finset.mem_filter.mp hK).2

  have happend (p : s.P') (hp : p ∈ s.I')
      (K : Finset s.P') (hK : K ∈ chains p) :
      (↑(insert p K) ⊆ s.I') ∧
        IsChainSet s.P' (insert p K) ∧
        s.chainSum (insert p K) y = s.chainSum K y + y p := by
    obtain ⟨hKI, hchain, hbelow⟩ := hparts p K hK
    have hpK : p ∉ K := by
      intro hpK
      exact (lt_irrefl p) (hbelow p hpK)
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hp
      · exact hKI ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hap | haK
      · rcases Finset.mem_insert.mp hb with hbp | hbK
        · exact Or.inl (le_of_eq (hap.trans hbp.symm))
        · apply Or.inr
          rw [hap]
          exact (hbelow b hbK).le
      · rcases Finset.mem_insert.mp hb with hbp | hbK
        · apply Or.inl
          rw [hbp]
          exact (hbelow a haK).le
        · exact hchain haK hbK hab
    · unfold Switch.chainSum
      rw [Finset.sum_insert hpK]
      exact add_comm _ _

  have hm0 (p : s.P') : 0 ≤ m p := by
    change 0 ≤ (chains p).sup' (hne p) (fun K => s.chainSum K y)
    rw [Finset.le_sup'_iff]
    exact ⟨∅, hempty p, by simp [Switch.chainSum]⟩

  have hvbound (p : s.P') (hp : p ∈ s.I') (c : ℝ)
      (hbound : ∀ K ∈ chains p, s.chainSum (insert p K) y ≤ c) :
      v p ≤ c := by
    have hm : m p ≤ c - y p := by
      change (chains p).sup' (hne p) (fun K => s.chainSum K y) ≤ c - y p
      rw [Finset.sup'_le_iff]
      intro K hK
      have hs := hbound K hK
      rw [(happend p hp K hK).2.2] at hs
      linarith
    change m p + y p ≤ c
    linarith

  refine ⟨m, v, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hm0 p, ?_, ?_, ?_⟩
    · change m p ≤ m p + y p
      linarith [hy.1 p hp]
    · apply hvbound p hp 1
      intro K hK
      obtain ⟨hKI, hchain, _⟩ := happend p hp K hK
      exact hy.2.2.2.2 (insert p K) hKI hchain
    · change y p = (m p + y p) - m p
      ring
  · intro p hp r hr hpr
    apply hvbound p hp (m r)
    intro K hK
    obtain ⟨hKI, hchain, _⟩ := happend p hp K hK
    have hnew : insert p K ∈ chains r := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hKI, hchain, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hpr
      · exact lt_trans ((hparts p K hK).2.2 a ha) hpr
    change s.chainSum (insert p K) y ≤
      (chains r).sup' (hne r) (fun K => s.chainSum K y)
    rw [Finset.le_sup'_iff]
    exact ⟨insert p K, hnew, le_rfl⟩
  · intro p hp r hr hpr
    apply hvbound p hp (y r)
    intro K hK
    obtain ⟨hKI, hchain, _⟩ := happend p hp K hK
    apply hy.2.2.2.1 r hr (insert p K) hKI hchain
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hpr
    · exact lt_trans ((hparts p K hK).2.2 a ha) hpr
  · intro p hp
    have hpI : p ∈ s.I' := s.q_minimal p.1 hp
    apply hvbound p hpI (s.L y)
    intro K hK
    obtain ⟨hKI, hchain, _⟩ := happend p hpI K hK
    apply chainSum_le_L s ?_ y
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hKI, hchain, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    · exact lt_trans
        (show r.1 < p.1 from (hparts p K hK).2.2 r hr) hp

/-- Clipping a point `y` of `B` at a height `h` with `L y < h < U y`: `y = z + (y - z)`, both parts scaled to `B` lie in `B`, `z` agrees with `y`
on the coordinates below `q`, and equals `h` on those above `q`. -/
private theorem base_clipping_strict
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (y : s.P' → ℝ) (hy : y ∈ s.B)
    (h : ℝ) (hlo : s.L y < h) (hhi : h < s.U y) :
    ∃ z : s.P' → ℝ,
      h⁻¹ • z ∈ s.B ∧
      (1 - h)⁻¹ • (y - z) ∈ s.B ∧
      (∀ p : s.P', p.1 < s.q → z p = y p) ∧
      ∀ r : s.P', s.q < r.1 → z r = h := by
  classical
  obtain ⟨m, v, hdata, hsep, hcross, hlow⟩ :=
    base_interval_representation s y hy
  have h0 : 0 < h := lt_of_le_of_lt (L_U_bounds s hy).1 hlo
  have h1 : h < 1 := lt_of_lt_of_le hhi (L_U_bounds s hy).2.2
  have hc : 0 < 1 - h := sub_pos.mpr h1
  let z : s.P' → ℝ := fun p =>
    if p ∈ s.I' then min (v p) h - min (m p) h else min (y p) h
  let w : s.P' → ℝ := fun p =>
    if p ∈ s.I' then max (v p - h) 0 - max (m p - h) 0
    else max (y p - h) 0
  have hzB : h⁻¹ • z ∈ s.B := by
    refine normalized_interval_mem_base s
      (fun p => min (m p) h) (fun p => min (v p) h)
      (fun p => min (y p) h) h h0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact le_min (hdata p hp).1 h0.le
    · intro p hp
      exact min_le_min (hdata p hp).2.1 le_rfl
    · intro p hp
      exact min_le_right _ _
    · intro p hp r hr hpr
      exact min_le_min (hsep p hp r hr hpr) le_rfl
    · intro p hp r hr hpr
      exact min_le_min (hcross p hp r hr hpr) le_rfl
    · intro r hr
      exact ⟨le_min (hy.2.1 r hr).1 h0.le, min_le_right _ _⟩
    · intro r r' hr hr' hrr'
      exact min_le_min (hy.2.2.1 r r' hr hr' hrr') le_rfl
  have hwB : (1 - h)⁻¹ • w ∈ s.B := by
    refine normalized_interval_mem_base s
      (fun p => max (m p - h) 0) (fun p => max (v p - h) 0)
      (fun p => max (y p - h) 0) (1 - h) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact le_max_right _ _
    · intro p hp
      exact max_le_max (sub_le_sub_right (hdata p hp).2.1 h) le_rfl
    · intro p hp
      apply max_le
      · linarith [(hdata p hp).2.2.1]
      · exact hc.le
    · intro p hp r hr hpr
      exact max_le_max (sub_le_sub_right (hsep p hp r hr hpr) h) le_rfl
    · intro p hp r hr hpr
      exact max_le_max (sub_le_sub_right (hcross p hp r hr hpr) h) le_rfl
    · intro r hr
      refine ⟨le_max_right _ _, max_le ?_ hc.le⟩
      linarith [(hy.2.1 r hr).2]
    · intro r r' hr hr' hrr'
      exact max_le_max
        (sub_le_sub_right (hy.2.2.1 r r' hr hr' hrr') h) le_rfl
  have hsplit : y - z = w := by
    funext p
    by_cases hp : p ∈ s.I'
    · simp only [Pi.sub_apply, z, w, if_pos hp]
      rw [(hdata p hp).2.2.2]
      have hv := sub_min_eq_positive_part (v p) h
      have hm := sub_min_eq_positive_part (m p) h
      linarith
    · simpa only [Pi.sub_apply, z, w, if_neg hp] using
        sub_min_eq_positive_part (y p) h
  refine ⟨z, hzB, ?_, ?_, ?_⟩
  · rw [hsplit]
    exact hwB
  · intro p hp
    have hpI : p ∈ s.I' := s.q_minimal p.1 hp
    have hv : v p ≤ h := (lt_of_le_of_lt (hlow p hp) hlo).le
    have hm : m p ≤ h := le_trans (hdata p hpI).2.1 hv
    simp only [z, if_pos hpI, min_eq_left hv, min_eq_left hm]
    exact (hdata p hpI).2.2.2.symm
  · intro r hr
    have hrI : r ∉ s.I' := not_mem_I_of_gt s hr
    have hyr : h ≤ y r :=
      (lt_of_lt_of_le hhi
        (U_le_upVal s (some_mem_upBranches s hr) y)).le
    simp only [z, if_neg hrI, min_eq_right hyr]

/-- If `x` lies in the relative interior of `E` and `L x < U x`, every direction of `E` can be split:
there is a direction `a` of `E` that agrees with it on the coordinates below `q` and vanishes on those above `q`. -/
theorem separated_directions {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (x : s.P' → ℝ) (hx : x ∈ intrinsicInterior ℝ E) (hLU : s.L x < s.U x) (δ : s.P' → ℝ) (hδ : δ ∈ vectorSpan ℝ E) :
    ∃ a ∈ vectorSpan ℝ E, (∀ p : s.P', p.1 < s.q → a p = δ p) ∧ ∀ r : s.P', s.q < r.1 → a r = 0 := by
  classical
  have hxE : x ∈ E := mem_of_intrinsicInterior hx
  have hxB : x ∈ s.B := hE.subset hxE
  obtain ⟨h, hLh, hhU⟩ := exists_between hLU
  obtain ⟨lo, hLlo, hloh⟩ := exists_between hLh
  obtain ⟨hi, hhhi, hhiU⟩ := exists_between hhU
  have h0 : 0 < h := lt_of_le_of_lt (L_U_bounds s hxB).1 hLh
  have h1 : h < 1 := lt_of_lt_of_le hhU (L_U_bounds s hxB).2.2

  -- Strict inequalities for the finitely many branches provide a neighbourhood.
  -- The extra margins let us use only the non-strict sup/inf characterizations.
  let N : Set (s.P' → ℝ) :=
    {y | (∀ K ∈ s.lowBranches, s.chainSum K y < lo) ∧
      ∀ j ∈ s.upBranches, hi < s.upVal j y}
  have hNopen : IsOpen N := by
    change IsOpen
      ({y : s.P' → ℝ | ∀ K ∈ s.lowBranches, s.chainSum K y < lo} ∩
        {y : s.P' → ℝ | ∀ j ∈ s.upBranches, hi < s.upVal j y})
    apply IsOpen.inter
    · refine isOpen_finset_all s.lowBranches
        (fun K y => s.chainSum K y < lo) ?_
      intro K hK
      apply isOpen_lt
      · unfold Switch.chainSum
        fun_prop
      · exact continuous_const
    · refine isOpen_finset_all s.upBranches
        (fun j y => hi < s.upVal j y) ?_
      intro j hj
      apply isOpen_lt continuous_const
      cases j with
      | none => exact continuous_const
      | some r => exact continuous_apply r
  have hxN : x ∈ N := by
    constructor
    · intro K hK
      exact lt_of_le_of_lt (chainSum_le_L s hK x) hLlo
    · intro j hj
      exact lt_of_lt_of_le hhiU (U_le_upVal s hj x)
  have hNwithin : N ∈ nhdsWithin x E :=
    nhdsWithin_le_nhds (hNopen.mem_nhds hxN)
  have hNE : N ∩ E ∈ nhdsWithin x E :=
    Filter.inter_mem hNwithin self_mem_nhdsWithin
  obtain ⟨ε, hε, hball⟩ := L42.exists_ball hx hNE
  obtain ⟨t, ht, _, htε⟩ := L42.exists_small hε (norm_nonneg δ)
  have hscaled : t • δ ∈ vectorSpan ℝ E :=
    (vectorSpan ℝ E).smul_mem t hδ
  have hnorm : ‖t • δ‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htε
  let y : s.P' → ℝ := x + t • δ
  have hyNE : y ∈ N ∩ E := hball (t • δ) hscaled hnorm
  have hyB : y ∈ s.B := hE.subset hyNE.2
  have hyL : s.L y < h := by
    have hbound : s.L y ≤ lo := by
      simp only [Switch.L, Finset.sup'_le_iff]
      intro K hK
      exact (hyNE.1.1 K hK).le
    exact lt_of_le_of_lt hbound hloh
  have hyU : h < s.U y := by
    have hbound : hi ≤ s.U y := by
      simp only [Switch.U, Finset.le_inf'_iff]
      intro j hj
      exact (hyNE.1.2 j hj).le
    exact lt_of_lt_of_le hhhi hbound

  -- Clip both points at the same height and preserve their common face.
  obtain ⟨zx, hzxB, hwxB, hxlow, hxup⟩ :=
    base_clipping_strict s x hxB h hLh hhU
  obtain ⟨zy, hzyB, hwyB, hylow, hyup⟩ :=
    base_clipping_strict s y hyB h hyL hyU
  have hzxE : h⁻¹ • zx ∈ E :=
    normalized_clipping_mem_face hE hxE h0 h1 hzxB hwxB
  have hzyE : h⁻¹ • zy ∈ E :=
    normalized_clipping_mem_face hE hyNE.2 h0 h1 hzyB hwyB
  have hnormalized :
      h⁻¹ • zy - h⁻¹ • zx ∈ vectorSpan ℝ E := by
    simpa only [vsub_eq_sub] using
      (vsub_mem_vectorSpan ℝ hzyE hzxE)
  have hdiff : zy - zx ∈ vectorSpan ℝ E := by
    have hmul := (vectorSpan ℝ E).smul_mem h hnormalized
    simpa [smul_sub, smul_smul, ne_of_gt h0] using hmul

  -- Divide the difference of the clipping components by the line parameter.
  refine ⟨t⁻¹ • (zy - zx),
    (vectorSpan ℝ E).smul_mem t⁻¹ hdiff, ?_, ?_⟩
  · intro p hp
    change t⁻¹ * (zy p - zx p) = δ p
    rw [hylow p hp, hxlow p hp]
    change t⁻¹ * ((x p + t * δ p) - x p) = δ p
    rw [add_sub_cancel_left, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt ht), one_mul]
  · intro r hr
    change t⁻¹ * (zy r - zx r) = 0
    rw [hyup r hr, hxup r hr, sub_self, mul_zero]

/-- If `L x < U x`, the direction spaces of the two cells span that of `E`, and their intersection is that of the common cell. -/
private theorem strict_direction_relations
    {P : Type u} [Fintype P] [PartialOrder P]
    (s : Switch P) (E : Set (s.P' → ℝ)) (hE : IsFace s.B E)
    (x : s.P' → ℝ) (hx : x ∈ intrinsicInterior ℝ E)
    (hLU : s.L x < s.U x)
    (hsep :
      ∀ δ ∈ vectorSpan ℝ E,
        ∃ a ∈ vectorSpan ℝ E,
          (∀ p : s.P', p.1 < s.q → a p = δ p) ∧
            ∀ r : s.P', s.q < r.1 → a r = 0)
    (A : Set (s.P' → ℝ)) (hA : A ∈ s.restrict s.cellsS E)
    (D : Set (s.P' → ℝ)) (hD : D ∈ s.restrict s.cellsT E)
    (hxA : x ∈ intrinsicInterior ℝ A)
    (hxD : x ∈ intrinsicInterior ℝ D) :
    vectorSpan ℝ E ≤ vectorSpan ℝ A ⊔ vectorSpan ℝ D ∧
      vectorSpan ℝ (A ∩ D) = vectorSpan ℝ A ⊓ vectorSpan ℝ D := by
  constructor
  · intro δ hδ
    obtain ⟨a, ha, hlow, hup⟩ := hsep δ hδ
    have haD : a ∈ vectorSpan ℝ D :=
      direction_mem_upper_cell s E hE x hx D hD
        (mem_of_intrinsicInterior hxD) a ha hup
    have hdiff : δ - a ∈ vectorSpan ℝ E :=
      (vectorSpan ℝ E).sub_mem hδ ha
    have hzero : ∀ p : s.P', p.1 < s.q → (δ - a) p = 0 := by
      intro p hp
      simp only [Pi.sub_apply, hlow p hp, sub_self]
    have hdiffA : δ - a ∈ vectorSpan ℝ A :=
      direction_mem_lower_cell s E hE x hx A hA
        (mem_of_intrinsicInterior hxA) (δ - a) hdiff hzero
    exact Submodule.mem_sup.mpr
      ⟨δ - a, hdiffA, a, haD, sub_add_cancel δ a⟩
  · exact vectorSpan_inter_of_common_intrinsicInterior hxA hxD

/-- Proposition 3.4 of the paper. Fourier, arXiv:2609.23629v1, Proposition 5.2, verbatim: "(Relative transversality) The subdivisions S and T
determined by L and U are transverse relative to every face of B." -/
theorem transverse_every_switch {P : Type u} [Fintype P] [PartialOrder P] (s : Switch P) : s.Transverse := by
  intro E hE x hx A hA D hD hxA hxD
  by_cases hLU : s.L x = s.U x
  · exact transverse_equal_at s E hE x hx hLU A hA D hD hxA hxD
  · have hxB : x ∈ s.B := hE.subset (mem_of_intrinsicInterior hx)
    have hlt : s.L x < s.U x :=
      (lt_or_eq_of_le (base_L_le_U s hxB)).resolve_right hLU
    have hsep :
        ∀ δ ∈ vectorSpan ℝ E,
          ∃ a ∈ vectorSpan ℝ E,
            (∀ p : s.P', p.1 < s.q → a p = δ p) ∧
              ∀ r : s.P', s.q < r.1 → a r = 0 := by
      intro δ hδ
      exact separated_directions s E hE x hx hlt δ hδ
    have hrelations :=
      strict_direction_relations s E hE x hx hlt hsep A hA D hD hxA hxD
    have hAE : A ⊆ E := restriction_subset (s := s) hA
    have hDE : D ⊆ E := restriction_subset (s := s) hD
    have hAspan : vectorSpan ℝ A ≤ vectorSpan ℝ E := by
      first
      | exact vectorSpan_mono ℝ hAE
      | exact vectorSpan_mono hAE
    have hDspan : vectorSpan ℝ D ≤ vectorSpan ℝ E := by
      first
      | exact vectorSpan_mono ℝ hDE
      | exact vectorSpan_mono hDE
    have hsup :
        vectorSpan ℝ A ⊔ vectorSpan ℝ D = vectorSpan ℝ E :=
      le_antisymm (sup_le hAspan hDspan) hrelations.1
    exact dimension_formula_of_spans hsup hrelations.2

end HibiLi.Proofs
