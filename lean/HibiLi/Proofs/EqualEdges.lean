/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HibiLi.Defs.All
public import HibiLi.Polytope.FiniteFaces
public import HibiLi.Polytope.Affine
public import HibiLi.Polytope.Conventions
public import HibiLi.Proofs.Cov1

@[expose] public section

/-! # The order polytope and the chain polytope have the same number of edges

Theorem 2.1 of Hibi, Li, Sahara and Shikama, Discrete Math. 340 (2017), arXiv:1508.00187v3. The vertices of `O(P)` are given by the ideals of
`P`, those of `C(P)` by the antichains. Two different ideals span an edge exactly when one contains the other and their difference is connected
by comparable pairs. Two different antichains span an edge exactly when their symmetric difference is connected in this way. The file proves both
statements and a bijection between the two sets of pairs. -/

namespace HibiLi.Proofs

universe u

section Combinatorics

variable {P : Type u} [PartialOrder P]

/-- Every element of a finite set lies below a maximal element and
above a minimal element of that set. -/
private theorem finite_set_extrema {T : Set P} (hT : T.Finite)
    {x : P} (hx : x ∈ T) :
    (∃ m ∈ T, x ≤ m ∧ ∀ y ∈ T, m ≤ y → y = m) ∧
    (∃ m ∈ T, m ≤ x ∧ ∀ y ∈ T, y ≤ m → y = m) := by
  classical
  have hmax :
      ∀ (Q : Type u) [PartialOrder Q] (s : Finset Q) (a : Q), a ∈ s →
        ∃ m ∈ s, a ≤ m ∧ ∀ b ∈ s, m ≤ b → b = m := by
    intro Q _ s
    induction s using Finset.induction_on with
    | empty =>
        intro a ha
        simp at ha
    | @insert a s ha ih =>
        intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx
        · subst x
          by_cases hex : ∃ y ∈ s, a ≤ y
          · obtain ⟨y, hy, hay⟩ := hex
            obtain ⟨m, hm, hym, hmmax⟩ := ih y hy
            refine ⟨m, Finset.mem_insert_of_mem hm, hay.trans hym, ?_⟩
            intro z hz hmz
            rcases Finset.mem_insert.mp hz with hza | hz
            · subst z
              exact le_antisymm (hay.trans hym) hmz
            · exact hmmax z hz hmz
          · refine ⟨a, Finset.mem_insert_self _ _, le_rfl, ?_⟩
            intro z hz haz
            rcases Finset.mem_insert.mp hz with hza | hz
            · subst z
              rfl
            · exact False.elim (hex ⟨z, hz, haz⟩)
        · obtain ⟨m, hm, hxm, hmmax⟩ := ih x hx
          by_cases hma : m ≤ a
          · refine ⟨a, Finset.mem_insert_self _ _, hxm.trans hma, ?_⟩
            intro z hz haz
            rcases Finset.mem_insert.mp hz with hza | hz
            · subst z
              rfl
            · have hzm : z = m := hmmax z hz (hma.trans haz)
              apply le_antisymm ?_ haz
              simpa only [hzm] using hma
          · refine ⟨m, Finset.mem_insert_of_mem hm, hxm, ?_⟩
            intro z hz hmz
            rcases Finset.mem_insert.mp hz with hza | hz
            · subst z
              exact False.elim (hma hmz)
            · exact hmmax z hz hmz
  have hmem (a : P) : a ∈ hT.toFinset ↔ a ∈ T := by
    simp
  obtain ⟨M, hM, hxM, hMmax⟩ :=
    hmax P hT.toFinset x ((hmem x).mpr hx)
  obtain ⟨m, hm, hmx, hmmin⟩ :=
    hmax Pᵒᵈ hT.toFinset x ((hmem x).mpr hx)
  refine ⟨⟨M, (hmem M).mp hM, hxM, ?_⟩,
    ⟨m, (hmem m).mp hm, hmx, ?_⟩⟩
  · intro y hy hMy
    exact hMmax y ((hmem y).mpr hy) hMy
  · intro y hy hym
    exact hmmin y ((hmem y).mpr hy) hym

/-- `S` is not empty and connected by comparable pairs: it is not the union of two disjoint nonempty parts without a comparison between them. -/
private def EdgeConnected (S : Set P) : Prop :=
  S.Nonempty ∧
    ∀ S₁ S₂ : Set P,
      S = S₁ ∪ S₂ →
      S₁.Nonempty →
      S₂.Nonempty →
      Disjoint S₁ S₂ →
      (∀ x ∈ S₁, ∀ y ∈ S₂, ¬ x ≤ y ∧ ¬ y ≤ x) →
      False

private theorem edgeConnected_singleton (p : P) :
    EdgeConnected ({p} : Set P) := by
  refine ⟨⟨p, by simp⟩, ?_⟩
  intro S₁ S₂ hsplit h₁ h₂ hdisj _hsep
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  have hx' : x ∈ ({p} : Set P) := by
    rw [hsplit]
    exact Or.inl hx
  have hy' : y ∈ ({p} : Set P) := by
    rw [hsplit]
    exact Or.inr hy
  have hxp : x = p := Set.mem_singleton_iff.mp hx'
  have hyp : y = p := Set.mem_singleton_iff.mp hy'
  apply (Set.disjoint_left.mp hdisj) hx
  simpa only [hxp, hyp] using hy

/-- Equality on comparable elements implies constancy on a connected set. -/
private theorem edgeConnected_constant {α : Type*} {S : Set P}
    (hS : EdgeConnected S) (f : P → α)
    (hcomp : ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x → f x = f y) :
    ∃ c, ∀ x ∈ S, f x = c := by
  classical
  obtain ⟨p, hp⟩ := hS.1
  refine ⟨f p, ?_⟩
  intro q hq
  by_contra hqp
  apply hS.2
    {x | x ∈ S ∧ f x = f p}
    {x | x ∈ S ∧ f x ≠ f p}
  · ext x
    change x ∈ S ↔
      (x ∈ S ∧ f x = f p) ∨ (x ∈ S ∧ f x ≠ f p)
    constructor
    · intro hx
      by_cases hfx : f x = f p
      · exact Or.inl ⟨hx, hfx⟩
      · exact Or.inr ⟨hx, hfx⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
  · exact ⟨p, hp, rfl⟩
  · exact ⟨q, hq, hqp⟩
  · apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.2
  · intro x hx y hy
    constructor
    · intro hxy
      exact hy.2 ((hcomp x hx.1 y hy.1 (Or.inl hxy)).symm.trans hx.2)
    · intro hyx
      exact hy.2 ((hcomp x hx.1 y hy.1 (Or.inr hyx)).symm.trans hx.2)

private theorem antichain_eq_of_comparable {S : Set P}
    (hS : IsAntichain (· ≤ ·) S) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y ∨ y ≤ x) :
    x = y := by
  by_contra hne
  rcases hxy with hxy | hyx
  · exact hS hx hy hne hxy
  · exact hS hy hx (fun heq => hne heq.symm) hyx

/-- A connected antichain has at most one element. -/
private theorem edgeConnected_antichain_subsingleton {S : Set P}
    (hS : EdgeConnected S) (hanti : IsAntichain (· ≤ ·) S) :
    S.Subsingleton := by
  obtain ⟨c, hc⟩ := edgeConnected_constant hS (fun x : P => x) (by
    intro x hx y hy hxy
    exact antichain_eq_of_comparable hanti hx hy hxy)
  intro x hx y hy
  exact (hc x hx).trans (hc y hy).symm

/-- If both sides of a connected symmetric difference are nonempty,
some comparison crosses between them. -/
private theorem edgeConnected_cross_comparison {A B : Set P}
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hA : (A \ B).Nonempty) (hB : (B \ A).Nonempty) :
    ∃ a ∈ A \ B, ∃ b ∈ B \ A, a ≤ b ∨ b ≤ a := by
  classical
  by_contra hn
  refine hS.2 (A \ B) (B \ A) rfl hA hB ?_ ?_
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 hy.1
  · intro a ha b hb
    constructor
    · intro hab
      exact hn ⟨a, ha, b, hb, Or.inl hab⟩
    · intro hba
      exact hn ⟨a, ha, b, hb, Or.inr hba⟩

/-- The orientation used to represent an unordered chain-polytope edge. -/
private def EdgeOrientation (A B : Set P) : Prop :=
  (A \ B).Nonempty ∧
    ∀ a ∈ A \ B, ∀ b ∈ B \ A, a ≤ b ∨ b ≤ a → b < a

/-- The two orders of a connected pair cannot both have the chosen orientation. -/
private theorem edgeOrientation_not_reverse {A B : Set P}
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hAB : EdgeOrientation A B) (hBA : EdgeOrientation B A) :
    False := by
  obtain ⟨a, ha, b, hb, hcomp⟩ :=
    edgeConnected_cross_comparison hS hAB.1 hBA.1
  have hba : b < a := hAB.2 a ha b hb hcomp
  have hab : a < b :=
    hBA.2 b hb a ha (hcomp.elim Or.inr Or.inl)
  exact lt_asymm hba hab

/-- The elements participating in a comparison directed from `B` up to `A`. -/
private def EdgeUpperTag (A B : Set P) (x : P) : Prop :=
  (x ∈ A ∧ ∃ b ∈ B, b < x) ∨
    (x ∈ B ∧ ∃ a ∈ A, x < a)

/-- A comparison between the two antichains preserves the direction tag. -/
private theorem edgeUpperTag_cross {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    {a b : P} (ha : a ∈ A \ B) (hb : b ∈ B \ A)
    (hcomp : a ≤ b ∨ b ≤ a) :
    EdgeUpperTag A B a ↔ EdgeUpperTag A B b := by
  rcases hcomp with hab | hba
  · have hab' : a < b := lt_of_le_of_ne hab (by
      rintro rfl
      exact ha.2 hb.1)
    have hna : ¬ EdgeUpperTag A B a := by
      intro ht
      rcases ht with ht | ht
      · obtain ⟨_, d, hd, hda⟩ := ht
        have hdb : d < b := lt_trans hda hab'
        exact hB hd hb.1 hdb.ne hdb.le
      · exact ha.2 ht.1
    have hnb : ¬ EdgeUpperTag A B b := by
      intro ht
      rcases ht with ht | ht
      · exact hb.2 ht.1
      · obtain ⟨_, d, hd, hbd⟩ := ht
        have had : a < d := lt_trans hab' hbd
        exact hA ha.1 hd had.ne had.le
    constructor
    · intro ht
      exact False.elim (hna ht)
    · intro ht
      exact False.elim (hnb ht)
  · have hba' : b < a := lt_of_le_of_ne hba (by
      rintro rfl
      exact ha.2 hb.1)
    constructor
    · intro _
      exact Or.inr ⟨hb.1, a, ha.1, hba'⟩
    · intro _
      exact Or.inl ⟨ha.1, b, hb.1, hba'⟩

/-- One descending comparison fixes every comparison in a connected
symmetric difference of antichains. -/
private theorem edgeOrientation_of_descending {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    {a b : P} (ha : a ∈ A \ B) (hb : b ∈ B \ A)
    (hba : b < a) :
    EdgeOrientation A B := by
  obtain ⟨c, hc⟩ := edgeConnected_constant hS (EdgeUpperTag A B) (by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact congrArg (EdgeUpperTag A B)
        (antichain_eq_of_comparable hA hx.1 hy.1 hxy)
    · exact propext (edgeUpperTag_cross hA hB hx hy hxy)
    · exact (propext
        (edgeUpperTag_cross hA hB hy hx (hxy.elim Or.inr Or.inl))).symm
    · exact congrArg (EdgeUpperTag A B)
        (antichain_eq_of_comparable hB hx.1 hy.1 hxy))
  have hcTrue : c := by
    rw [← hc a (Or.inl ha)]
    exact Or.inl ⟨ha.1, b, hb.1, hba⟩
  refine ⟨⟨a, ha⟩, ?_⟩
  intro x hx y hy hxy
  have ht : EdgeUpperTag A B x := by
    rw [hc x (Or.inl hx)]
    exact hcTrue
  rcases hxy with hxy | hyx
  · rcases ht with ht | ht
    · obtain ⟨_, d, hd, hdx⟩ := ht
      have hdy : d < y := lt_of_lt_of_le hdx hxy
      exact False.elim (hB hd hy.1 hdy.ne hdy.le)
    · exact False.elim (hx.2 ht.1)
  · exact lt_of_le_of_ne hyx (by
      rintro rfl
      exact hx.2 hy.1)

/-- A connected symmetric difference of antichains admits the chosen
orientation in one of its two orders, including the singleton case. -/
private theorem edgeOrientation_exists {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A))) :
    EdgeOrientation A B ∨ EdgeOrientation B A := by
  classical
  have hS' : EdgeConnected ((B \ A) ∪ (A \ B)) := by
    rw [Set.union_comm]
    exact hS
  by_cases hAne : (A \ B).Nonempty
  · by_cases hBne : (B \ A).Nonempty
    · obtain ⟨a, ha, b, hb, hcomp⟩ :=
        edgeConnected_cross_comparison hS hAne hBne
      rcases hcomp with hab | hba
      · right
        apply edgeOrientation_of_descending hB hA hS' hb ha
        exact lt_of_le_of_ne hab (by
          rintro rfl
          exact ha.2 hb.1)
      · left
        apply edgeOrientation_of_descending hA hB hS ha hb
        exact lt_of_le_of_ne hba (by
          rintro rfl
          exact ha.2 hb.1)
    · left
      refine ⟨hAne, ?_⟩
      intro a ha b hb _
      exact False.elim (hBne ⟨b, hb⟩)
  · have hBne : (B \ A).Nonempty := by
      obtain ⟨x, hx⟩ := hS.1
      rcases hx with hx | hx
      · exact False.elim (hAne ⟨x, hx⟩)
      · exact ⟨x, hx⟩
    right
    refine ⟨hBne, ?_⟩
    intro b hb a ha _
    exact False.elim (hAne ⟨a, ha⟩)

/-- Exactly one of the two orders satisfies the orientation condition. -/
private theorem edgeOrientation_unique_order {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A))) :
    (EdgeOrientation A B ∧ ¬ EdgeOrientation B A) ∨
      (EdgeOrientation B A ∧ ¬ EdgeOrientation A B) := by
  rcases edgeOrientation_exists hA hB hS with hAB | hBA
  · exact Or.inl ⟨hAB, fun hBA => edgeOrientation_not_reverse hS hAB hBA⟩
  · right
    refine ⟨hBA, ?_⟩
    intro hAB
    exact edgeOrientation_not_reverse hS hAB hBA

/-- One of the two intermediate ideals obtained from a separated splitting. -/
private theorem split_lower_left {I J D₁ D₂ : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hD : J \ I = D₁ ∪ D₂)
    (hsep : ∀ x ∈ D₁, ∀ y ∈ D₂, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsLowerSet (I ∪ D₁) := by
  intro y x hxy hy
  rcases hy with hy | hy
  · exact Or.inl (hI hxy hy)
  · by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · have hyD : y ∈ J \ I := by
        rw [hD]
        exact Or.inl hy
      have hxJ : x ∈ J := hJ hxy hyD.1
      have hxD : x ∈ D₁ ∪ D₂ := by
        rw [← hD]
        exact ⟨hxJ, hxI⟩
      rcases hxD with hx₁ | hx₂
      · exact Or.inr hx₁
      · exact False.elim ((hsep y hy x hx₂).2 hxy)

/-- Both intermediate sets in the order-polytope midpoint obstruction are ideals. -/
private theorem split_lower_sets {I J D₁ D₂ : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hD : J \ I = D₁ ∪ D₂)
    (hsep : ∀ x ∈ D₁, ∀ y ∈ D₂, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsLowerSet (I ∪ D₁) ∧ IsLowerSet (I ∪ D₂) := by
  refine ⟨split_lower_left hI hJ hD hsep, ?_⟩
  apply split_lower_left hI hJ (hD.trans (Set.union_comm D₁ D₂))
  intro x hx y hy
  exact ⟨(hsep y hy x hx).2, (hsep y hy x hx).1⟩

end Combinatorics

section EdgeGeometry

variable {P : Type u} [Fintype P]

private theorem edge_segment_swap (v w : P → ℝ) :
    segment ℝ v w = segment ℝ w v := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨b, a, hb, ha, by linarith, (add_comm _ _).trans hcomb⟩
  · rintro ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨b, a, hb, ha, by linarith, (add_comm _ _).trans hcomb⟩

/-- The parallelogram test for an exposed face. No vertex assumption is needed. -/
private theorem edge_face_parallelogram
    {Q F : Set (P → ℝ)} {v w v' w' : P → ℝ}
    (hF : IsFace Q F) (hv : v ∈ F) (hw : w ∈ F)
    (hv' : v' ∈ Q) (hw' : w' ∈ Q)
    (hsum : v + w = v' + w') :
    v' ∈ F ∧ w' ∈ F := by
  obtain ⟨l, hl⟩ := hF.2 hF.1
  rw [hl] at hv hw ⊢
  have hvw : l v = l w :=
    le_antisymm (hw.2 v hv.1) (hv.2 w hw.1)
  have hsuml : l v + l w = l v' + l w' := by
    simpa only [map_add] using congrArg l hsum
  have hv'le : l v' ≤ l v := hv.2 v' hv'
  have hw'le : l w' ≤ l v := hv.2 w' hw'
  have hv'eq : l v' = l v := by linarith
  have hw'eq : l w' = l v := by linarith
  refine ⟨⟨hv', ?_⟩, ⟨hw', ?_⟩⟩
  · intro y hy
    rw [hv'eq]
    exact hv.2 y hy
  · intro y hy
    rw [hw'eq]
    exact hv.2 y hy

/-- A zero-one point on a segment between zero-one points is an endpoint. -/
private theorem edge_zeroOne_segment_endpoints
    {v w z : P → ℝ}
    (hv : v ∈ zeroOneVectors P)
    (hw : w ∈ zeroOneVectors P)
    (hz : z ∈ zeroOneVectors P)
    (hseg : z ∈ segment ℝ v w) :
    z = v ∨ z = w := by
  classical
  rcases hseg with ⟨a, b, _ha, _hb, hab, hcomb⟩
  by_cases hvw : v = w
  · subst w
    left
    calc
      z = a • v + b • v := hcomb.symm
      _ = (a + b) • v := (add_smul a b v).symm
      _ = v := by rw [hab, one_smul]
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ w p := by
    by_contra hn
    apply hvw
    funext p
    by_contra hp
    exact hn ⟨p, hp⟩
  have hcoord : a * v p + b * w p = z p := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb p
  have hzero : a = 0 ∨ b = 0 := by
    rcases hv p with hv0 | hv1
    · rcases hw p with hw0 | hw1
      · exact False.elim (hp (hv0.trans hw0.symm))
      · rcases hz p with hz0 | hz1
        · right
          simpa [hv0, hw1, hz0] using hcoord
        · have hb1 : b = 1 := by
            simpa [hv0, hw1, hz1] using hcoord
          left
          linarith
    · rcases hw p with hw0 | hw1
      · rcases hz p with hz0 | hz1
        · left
          simpa [hv1, hw0, hz0] using hcoord
        · have ha1 : a = 1 := by
            simpa [hv1, hw0, hz1] using hcoord
          right
          linarith
      · exact False.elim (hp (hv1.trans hw1.symm))
  rcases hzero with ha0 | hb0
  · right
    have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hcomb.symm
  · left
    have ha1 : a = 1 := by linarith
    simpa [ha1, hb0] using hcomb.symm

/-- A one-dimensional set cannot contain three distinct zero-one points. -/
private theorem edge_zeroOne_one_dim_endpoints
    {F : Set (P → ℝ)} {v w z : P → ℝ}
    (hdim : adim F = 1)
    (hv : v ∈ zeroOneVectors P)
    (hw : w ∈ zeroOneVectors P)
    (hz : z ∈ zeroOneVectors P)
    (hvw : v ≠ w)
    (hvF : v ∈ F) (hwF : w ∈ F) (hzF : z ∈ F) :
    z = v ∨ z = w := by
  classical
  have hdim' : Module.finrank ℝ (vectorSpan ℝ F) = 1 := hdim
  have hspan :
      vectorSpan ℝ F = Submodule.span ℝ ({v - w} : Set (P → ℝ)) := by
    first
    | exact eq_span_singleton_of_mem_of_finrank_eq_one hdim'
        (vsub_mem_vectorSpan ℝ hvF hwF) (sub_ne_zero.mpr hvw)
    | exact Module.eq_span_singleton_of_mem_of_finrank_eq_one hdim'
        (vsub_mem_vectorSpan ℝ hvF hwF) (sub_ne_zero.mpr hvw)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • (v - w) = z - w := by
    apply Submodule.mem_span_singleton.mp
    rw [← hspan]
    exact vsub_mem_vectorSpan ℝ hzF hwF
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ w p := by
    by_contra hn
    apply hvw
    funext p
    by_contra hp
    exact hn ⟨p, hp⟩
  have hcoord : c * (v p - w p) = z p - w p := by
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using congrFun hc p
  have hzb : 0 ≤ z p ∧ z p ≤ 1 := by
    rcases hz p with hz0 | hz1
    · simp [hz0]
    · simp [hz1]
  have hcoef : 0 ≤ c ∧ c ≤ 1 := by
    rcases hv p with hv0 | hv1
    · rcases hw p with hw0 | hw1
      · exact False.elim (hp (hv0.trans hw0.symm))
      · constructor <;> nlinarith [hzb.1, hzb.2]
    · rcases hw p with hw0 | hw1
      · constructor <;> nlinarith [hzb.1, hzb.2]
      · exact False.elim (hp (hv1.trans hw1.symm))
  have hcomb : c • v + (1 - c) • w = z := by
    funext x
    have hcx : c * (v x - w x) = z x - w x := by
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using congrFun hc x
    change c * v x + (1 - c) * w x = z x
    nlinarith only [hcx]
  apply edge_zeroOne_segment_endpoints hv hw hz
  exact ⟨c, 1 - c, hcoef.1, by linarith [hcoef.2], by ring, hcomb⟩

/-- Every one-dimensional face of a finite zero-one hull is the segment
between two distinct generators that belong to the face. -/
private theorem edge_one_face_segment_zeroOne
    {V F : Set (P → ℝ)}
    (hV : V.Finite)
    (hzero : ∀ v ∈ V, v ∈ zeroOneVectors P)
    (hface : IsFace (convexHull ℝ V) F)
    (hdim : adim F = 1) :
    ∃ v ∈ V ∩ F, ∃ w ∈ V ∩ F,
      v ≠ w ∧ F = segment ℝ v w := by
  classical
  have hHull : F = convexHull ℝ (V ∩ F) :=
    hface.eq_convexHull_inter hV
  have hTne : (V ∩ F).Nonempty := by
    by_contra hn
    have hempty : V ∩ F = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hn ⟨x, hx⟩)
      · intro hx
        exact False.elim hx
    have hFempty : F = ∅ := by
      simpa [hempty] using hHull
    obtain ⟨x, hx⟩ := hface.1
    rw [hFempty] at hx
    exact hx
  obtain ⟨v, hv⟩ := hTne
  have hw_exists : ∃ w ∈ V ∩ F, w ≠ v := by
    by_contra hn
    have hTsingle : V ∩ F = {v} := by
      ext x
      constructor
      · intro hx
        apply Set.mem_singleton_iff.mpr
        by_contra hne
        exact hn ⟨x, hx, hne⟩
      · intro hx
        have hxeq : x = v := Set.mem_singleton_iff.mp hx
        simpa only [hxeq] using hv
    have hFsingle : F = {v} := by
      simpa only [hTsingle, convexHull_singleton] using hHull
    have hdim0 : adim F = 0 := by
      rw [hFsingle]
      simp [adim, vectorSpan_singleton]
    omega
  obtain ⟨w, hw, hwv⟩ := hw_exists
  have hvw : v ≠ w := fun heq => hwv heq.symm
  have hTpair : V ∩ F = {v, w} := by
    ext z
    change z ∈ V ∩ F ↔ z = v ∨ z = w
    constructor
    · intro hz
      exact edge_zeroOne_one_dim_endpoints hdim
        (hzero v hv.1) (hzero w hw.1) (hzero z hz.1)
        hvw hv.2 hw.2 hz.2
    · rintro (rfl | rfl)
      · exact hv
      · exact hw
  refine ⟨v, hv, w, hw, hvw, ?_⟩
  calc
    F = convexHull ℝ (V ∩ F) := hHull
    _ = convexHull ℝ ({v, w} : Set (P → ℝ)) :=
      congrArg (convexHull ℝ) hTpair
    _ = segment ℝ v w := by
      first
      | exact convexHull_pair v w
      | exact convexHull_pair ℝ v w

/-- A different zero-one endpoint in a parallelogram prevents a segment
from being an exposed face. -/
private theorem edge_zeroOne_segment_not_face
    {Q : Set (P → ℝ)} {v w v' w' : P → ℝ}
    (hv : v ∈ zeroOneVectors P)
    (hw : w ∈ zeroOneVectors P)
    (hv' : v' ∈ zeroOneVectors P)
    (hv'Q : v' ∈ Q) (hw'Q : w' ∈ Q)
    (hne : v' ≠ v ∧ v' ≠ w)
    (hsum : v + w = v' + w') :
    ¬ IsFace Q (segment ℝ v w) := by
  intro hF
  have hvF : v ∈ segment ℝ v w := by
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
  have hwF : w ∈ segment ℝ v w := by
    exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  have hv'F : v' ∈ segment ℝ v w :=
    (edge_face_parallelogram hF hvF hwF hv'Q hw'Q hsum).1
  rcases edge_zeroOne_segment_endpoints hv hw hv' hv'F with heq | heq
  · exact hne.1 heq
  · exact hne.2 heq

end EdgeGeometry

section Indicators

variable {P : Type u} [Fintype P] [PartialOrder P]

private theorem edge_setVector_injective :
    Function.Injective (setVector (P := P)) := by
  intro A B hAB
  ext p
  have hp : setVector A p = setVector B p := congrFun hAB p
  constructor
  · intro hA
    apply (setVector_eq_one B p).mp
    rw [← hp]
    exact (setVector_eq_one A p).mpr hA
  · intro hB
    apply (setVector_eq_one A p).mp
    rw [hp]
    exact (setVector_eq_one B p).mpr hB

/-- Two nondegenerate indicator segments have the same endpoints up to swapping. -/
private theorem edge_setVector_segment_eq_or_swap
    {I J K L : Set P} (hne : I ≠ J)
    (hseg : segment ℝ (setVector I) (setVector J) =
      segment ℝ (setVector K) (setVector L)) :
    (I = K ∧ J = L) ∨ (I = L ∧ J = K) := by
  have hIseg : setVector I ∈ segment ℝ (setVector K) (setVector L) := by
    rw [← hseg]
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
  have hJseg : setVector J ∈ segment ℝ (setVector K) (setVector L) := by
    rw [← hseg]
    exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  have hI : I = K ∨ I = L := by
    rcases edge_zeroOne_segment_endpoints
        (setVector_zeroOne K) (setVector_zeroOne L)
        (setVector_zeroOne I) hIseg with h | h
    · exact Or.inl (edge_setVector_injective h)
    · exact Or.inr (edge_setVector_injective h)
  have hJ : J = K ∨ J = L := by
    rcases edge_zeroOne_segment_endpoints
        (setVector_zeroOne K) (setVector_zeroOne L)
        (setVector_zeroOne J) hJseg with h | h
    · exact Or.inl (edge_setVector_injective h)
    · exact Or.inr (edge_setVector_injective h)
  rcases hI with hIK | hIL
  · rcases hJ with hJK | hJL
    · exact False.elim (hne (hIK.trans hJK.symm))
    · exact Or.inl ⟨hIK, hJL⟩
  · rcases hJ with hJK | hJL
    · exact Or.inr ⟨hIL, hJK⟩
    · exact False.elim (hne (hIL.trans hJL.symm))

/-- Lower-set indicators satisfy the decreasing order convention. -/
private theorem lower_setVector_mem {I : Set P} (hI : IsLowerSet I) :
    setVector I ∈ orderPolytopeHL P := by
  classical
  constructor
  · intro p
    by_cases hp : p ∈ I <;> simp [setVector, hp]
  · intro p q hpq
    by_cases hq : q ∈ I
    · have hp : p ∈ I := hI hpq hq
      simp [setVector, hp, hq]
    · by_cases hp : p ∈ I <;> simp [setVector, hp, hq]

/-- The coordinates equal to one form a lower set in the decreasing convention. -/
private theorem lower_support {v : P → ℝ}
    (hv : v ∈ orderPolytopeHL P) :
    IsLowerSet {p | v p = 1} := by
  intro y x hxy hy
  change v y = 1 at hy
  change v x = 1
  have hle : v y ≤ v x := hv.2 x y hxy
  have hbound : v x ≤ 1 := (hv.1 x).2
  linarith

/-- The endpoints of a one-dimensional order-polytope face are indicators
of distinct lower sets. The finite-hull description is applied to the dual poset. -/
private theorem order_one_face_segment
    {F : Set (P → ℝ)}
    (hF : F ∈ faces (orderPolytopeHL P) 1) :
    ∃ I J : Set P,
      IsLowerSet I ∧ IsLowerSet J ∧ I ≠ J ∧
        F = segment ℝ (setVector I) (setVector J) := by
  classical
  obtain ⟨V, hzero, hHull⟩ :=
    (sec1_zero_one_polytopes_proved (OrderDual P)).1
  have hDual : orderPolytopeHL P = orderPolytope (OrderDual P) := by
    ext v
    constructor
    · intro hv
      refine ⟨hv.1, ?_⟩
      intro p q hpq
      exact hv.2 q p hpq
    · intro hv
      refine ⟨hv.1, ?_⟩
      intro p q hpq
      exact hv.2 q p hpq
  have hQ :
      orderPolytopeHL P =
        convexHull ℝ (V : Set (OrderDual P → ℝ)) :=
    hDual.trans hHull
  have hVz :
      ∀ v ∈ (V : Set (OrderDual P → ℝ)), v ∈ zeroOneVectors P := by
    intro v hv p
    exact hzero v hv p
  have hface : IsFace (orderPolytopeHL P) F := hF.1
  have hfaceHull :
      IsFace (convexHull ℝ (V : Set (OrderDual P → ℝ))) F := by
    rw [← hQ]
    exact hface
  obtain ⟨v, hv, w, hw, hvw, hseg⟩ :=
    edge_one_face_segment_zeroOne V.finite_toSet hVz hfaceHull hF.2
  have hvQ : v ∈ orderPolytopeHL P := hface.subset hv.2
  have hwQ : w ∈ orderPolytopeHL P := hface.subset hw.2
  have hvzero : v ∈ zeroOneVectors P := hVz v hv.1
  have hwzero : w ∈ zeroOneVectors P := hVz w hw.1
  refine ⟨{p | v p = 1}, {p | w p = 1},
    lower_support hvQ, lower_support hwQ, ?_, ?_⟩
  · intro heq
    apply hvw
    calc
      v = setVector {p | v p = 1} := (setVector_support hvzero).symm
      _ = setVector {p | w p = 1} := congrArg setVector heq
      _ = w := setVector_support hwzero
  · rw [setVector_support hvzero, setVector_support hwzero]
    exact hseg

/-- The endpoints of a one-dimensional chain-polytope face are indicators
of distinct antichains. -/
private theorem chain_one_face_segment
    {F : Set (P → ℝ)}
    (hF : F ∈ faces (chainPolytopeHL P) 1) :
    ∃ A B : Set P,
      IsAntichain (· ≤ ·) A ∧ IsAntichain (· ≤ ·) B ∧ A ≠ B ∧
        F = segment ℝ (setVector A) (setVector B) := by
  classical
  obtain ⟨V, hzero, hHull⟩ :=
    (sec1_zero_one_polytopes_proved P).2.1
  have hQ :
      chainPolytopeHL P = convexHull ℝ (V : Set (P → ℝ)) :=
    (sec2_HL_chain_convention_proved P).trans hHull
  have hVz : ∀ v ∈ (V : Set (P → ℝ)), v ∈ zeroOneVectors P := by
    intro v hv p
    exact hzero v hv p
  have hface : IsFace (chainPolytopeHL P) F := hF.1
  have hfaceHull : IsFace (convexHull ℝ (V : Set (P → ℝ))) F := by
    rw [← hQ]
    exact hface
  obtain ⟨v, hv, w, hw, hvw, hseg⟩ :=
    edge_one_face_segment_zeroOne V.finite_toSet hVz hfaceHull hF.2
  have hvQ : v ∈ chainPolytope P := by
    rw [← sec2_HL_chain_convention_proved P]
    exact hface.subset hv.2
  have hwQ : w ∈ chainPolytope P := by
    rw [← sec2_HL_chain_convention_proved P]
    exact hface.subset hw.2
  have hvzero : v ∈ zeroOneVectors P := hVz v hv.1
  have hwzero : w ∈ zeroOneVectors P := hVz w hw.1
  refine ⟨{p | v p = 1}, {p | w p = 1},
    support_antichain hvQ, support_antichain hwQ, ?_, ?_⟩
  · intro heq
    apply hvw
    calc
      v = setVector {p | v p = 1} := (setVector_support hvzero).symm
      _ = setVector {p | w p = 1} := congrArg setVector heq
      _ = w := setVector_support hwzero
  · rw [setVector_support hvzero, setVector_support hwzero]
    exact hseg

/-- The midpoint identity excluding incomparable ideals from being adjacent. -/
private theorem setVector_inter_union (I J : Set P) :
    setVector I + setVector J =
      setVector (I ∩ J) + setVector (I ∪ J) := by
  classical
  funext p
  by_cases hpI : p ∈ I <;>
    by_cases hpJ : p ∈ J <;>
      simp [setVector, hpI, hpJ]

/-- Incomparable lower sets cannot be the endpoints of an order-polytope edge. -/
private theorem order_segment_not_face_of_incomparable {I J : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hIJ : ¬ I ⊆ J) (hJI : ¬ J ⊆ I) :
    ¬ IsFace (orderPolytopeHL P)
      (segment ℝ (setVector I) (setVector J)) := by
  have hinter : IsLowerSet (I ∩ J) := by
    intro y x hxy hy
    exact ⟨hI hxy hy.1, hJ hxy hy.2⟩
  have hunion : IsLowerSet (I ∪ J) := by
    intro y x hxy hy
    rcases hy with hy | hy
    · exact Or.inl (hI hxy hy)
    · exact Or.inr (hJ hxy hy)
  have hneI : setVector (I ∩ J) ≠ setVector I := by
    intro heq
    have hsets : I ∩ J = I := edge_setVector_injective heq
    apply hIJ
    intro p hp
    have hp' : p ∈ I ∩ J := by
      rw [hsets]
      exact hp
    exact hp'.2
  have hneJ : setVector (I ∩ J) ≠ setVector J := by
    intro heq
    have hsets : I ∩ J = J := edge_setVector_injective heq
    apply hJI
    intro p hp
    have hp' : p ∈ I ∩ J := by
      rw [hsets]
      exact hp
    exact hp'.1
  exact edge_zeroOne_segment_not_face
    (setVector_zeroOne I) (setVector_zeroOne J)
    (setVector_zeroOne (I ∩ J))
    (lower_setVector_mem hinter) (lower_setVector_mem hunion)
    ⟨hneI, hneJ⟩ (setVector_inter_union I J)

/-- The indicator identity for a disjoint splitting of an ideal difference. -/
private theorem setVector_split_difference {I J D₁ D₂ : Set P}
    (hIJ : I ⊆ J) (hD : J \ I = D₁ ∪ D₂)
    (hdisj : Disjoint D₁ D₂) :
    setVector I + setVector J =
      setVector (I ∪ D₁) + setVector (I ∪ D₂) := by
  classical
  funext p
  have hDp : (p ∈ J ∧ p ∉ I) ↔ (p ∈ D₁ ∨ p ∈ D₂) := by
    change p ∈ J \ I ↔ p ∈ D₁ ∪ D₂
    rw [hD]
  have hIJp : p ∈ I → p ∈ J := fun hp => hIJ hp
  have hdisjp : ¬ (p ∈ D₁ ∧ p ∈ D₂) := by
    intro hp
    exact Set.disjoint_left.mp hdisj hp.1 hp.2
  by_cases hpI : p ∈ I <;>
    by_cases hpJ : p ∈ J <;>
      by_cases hp₁ : p ∈ D₁ <;>
        by_cases hp₂ : p ∈ D₂ <;>
          simp_all [setVector]

/-- A separated nontrivial splitting of the difference prevents adjacency. -/
private theorem order_segment_not_face_of_split {I J D₁ D₂ : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hIJ : I ⊆ J) (hD : J \ I = D₁ ∪ D₂)
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
    (hdisj : Disjoint D₁ D₂)
    (hsep : ∀ x ∈ D₁, ∀ y ∈ D₂, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ¬ IsFace (orderPolytopeHL P)
      (segment ℝ (setVector I) (setVector J)) := by
  have hsub₁ : D₁ ⊆ J \ I := by
    intro p hp
    rw [hD]
    exact Or.inl hp
  have hsub₂ : D₂ ⊆ J \ I := by
    intro p hp
    rw [hD]
    exact Or.inr hp
  obtain ⟨hleft, hright⟩ := split_lower_sets hI hJ hD hsep
  have hneI : setVector (I ∪ D₁) ≠ setVector I := by
    intro heq
    have hsets : I ∪ D₁ = I := edge_setVector_injective heq
    obtain ⟨p, hp⟩ := h₁
    have hpI : p ∈ I := by
      rw [← hsets]
      exact Or.inr hp
    exact (hsub₁ hp).2 hpI
  have hneJ : setVector (I ∪ D₁) ≠ setVector J := by
    intro heq
    have hsets : I ∪ D₁ = J := edge_setVector_injective heq
    obtain ⟨p, hp⟩ := h₂
    have hpUnion : p ∈ I ∪ D₁ := by
      rw [hsets]
      exact (hsub₂ hp).1
    rcases hpUnion with hpI | hp₁
    · exact (hsub₂ hp).2 hpI
    · exact Set.disjoint_left.mp hdisj hp₁ hp
  exact edge_zeroOne_segment_not_face
    (setVector_zeroOne I) (setVector_zeroOne J)
    (setVector_zeroOne (I ∪ D₁))
    (lower_setVector_mem hleft) (lower_setVector_mem hright)
    ⟨hneI, hneJ⟩ (setVector_split_difference hIJ hD hdisj)

/-- The endpoints of a segment face indexed by ideals are comparable by inclusion. -/
private theorem order_segment_ideals_comparable {I J : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hface : IsFace (orderPolytopeHL P)
      (segment ℝ (setVector I) (setVector J))) :
    I ⊆ J ∨ J ⊆ I := by
  classical
  by_cases hIJ : I ⊆ J
  · exact Or.inl hIJ
  · right
    by_contra hJI
    exact order_segment_not_face_of_incomparable hI hJ hIJ hJI hface

/-- For distinct nested ideals, a segment face has connected difference. -/
private theorem order_segment_connected_difference {I J : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hIJ : I ⊆ J) (hne : I ≠ J)
    (hface : IsFace (orderPolytopeHL P)
      (segment ℝ (setVector I) (setVector J))) :
    EdgeConnected (J \ I) := by
  classical
  constructor
  · by_contra hn
    apply hne
    ext p
    constructor
    · exact fun hp => hIJ hp
    · intro hpJ
      by_contra hpI
      exact hn ⟨p, hpJ, hpI⟩
  · intro D₁ D₂ hD h₁ h₂ hdisj hsep
    exact order_segment_not_face_of_split
      hI hJ hIJ hD h₁ h₂ hdisj hsep hface

/-- Every order-polytope edge has its ideal endpoints in strict inclusion
order, with connected difference. -/
private theorem order_one_face_connected_segment
    {F : Set (P → ℝ)}
    (hF : F ∈ faces (orderPolytopeHL P) 1) :
    ∃ I J : Set P,
      IsLowerSet I ∧ IsLowerSet J ∧ I ⊂ J ∧
        EdgeConnected (J \ I) ∧
        F = segment ℝ (setVector I) (setVector J) := by
  obtain ⟨I, J, hI, hJ, hne, hseg⟩ := order_one_face_segment hF
  have hface : IsFace (orderPolytopeHL P)
      (segment ℝ (setVector I) (setVector J)) := by
    rw [← hseg]
    exact hF.1
  rcases order_segment_ideals_comparable hI hJ hface with hIJ | hJI
  · have hstrict : I ⊂ J :=
      lt_of_le_not_ge hIJ
        (fun hJI => hne (Set.Subset.antisymm hIJ hJI))
    exact ⟨I, J, hI, hJ, hstrict,
      order_segment_connected_difference hI hJ hIJ hne hface, hseg⟩
  · have hseg' : F = segment ℝ (setVector J) (setVector I) :=
      hseg.trans (edge_segment_swap _ _)
    have hface' : IsFace (orderPolytopeHL P)
        (segment ℝ (setVector J) (setVector I)) := by
      rw [← hseg']
      exact hF.1
    have hstrict : J ⊂ I :=
      lt_of_le_not_ge hJI
        (fun hIJ => hne (Set.Subset.antisymm hIJ hJI))
    exact ⟨J, I, hJ, hI, hstrict,
      order_segment_connected_difference hJ hI hJI (Ne.symm hne) hface',
      hseg'⟩

end Indicators

/-- The pairs of ideals `I ⊂ J` with a connected difference. They index the edges of the order polytope. -/
private def OrderEdgeData (P : Type u) [PartialOrder P] : Type u :=
  {IJ : Set P × Set P //
    IsLowerSet IJ.1 ∧
    IsLowerSet IJ.2 ∧
    IJ.1 ⊂ IJ.2 ∧
    EdgeConnected (IJ.2 \ IJ.1)}

/-- The pairs of antichains with a connected symmetric difference, in the order that `EdgeOrientation` fixes. They index the edges of the chain
polytope. -/
private def ChainEdgeData (P : Type u) [PartialOrder P] : Type u :=
  {AB : Set P × Set P //
    IsAntichain (· ≤ ·) AB.1 ∧
    IsAntichain (· ≤ ·) AB.2 ∧
    EdgeConnected ((AB.1 \ AB.2) ∪ (AB.2 \ AB.1)) ∧
    EdgeOrientation AB.1 AB.2}

section EdgeMaps

variable {P : Type u} [PartialOrder P]

/-- The maximal elements of `T`. -/
private def edgeMax (T : Set P) : Set P :=
  {x | x ∈ T ∧ ∀ y ∈ T, x ≤ y → y = x}

/-- The minimal elements of `T`. -/
private def edgeMin (T : Set P) : Set P :=
  {x | x ∈ T ∧ ∀ y ∈ T, y ≤ x → y = x}

/-- The minimal elements of `D` if `D` has more than one element, otherwise the empty set. -/
private noncomputable def edgeExtra (D : Set P) : Set P := by
  classical
  exact if D.Subsingleton then ∅ else edgeMin D

/-- The map from pairs of ideals `(I, J)` to pairs of antichains, defined for all pairs of sets. The first antichain has the maximal elements of
`J`. The second one has the maximal elements that `I` and `J` share, and the minimal elements of `J \ I` if this set has more than one element. -/
private noncomputable def edgePhi (IJ : Set P × Set P) : Set P × Set P :=
  (edgeMax IJ.2, edgeExtra (IJ.2 \ IJ.1) ∪ (edgeMax IJ.1 ∩ edgeMax IJ.2))

/-- The ideal generated by `A`. -/
private def edgeDown (A : Set P) : Set P :=
  {x | ∃ a ∈ A, x ≤ a}

/-- The elements of the ideal of `A` that the inverse map takes out to get the smaller ideal. -/
private noncomputable def edgeRemoved (A B : Set P) : Set P := by
  classical
  exact if (B \ A).Nonempty
    then {x ∈ edgeDown A | ∃ b ∈ B \ A, b ≤ x}
    else A \ B

/-- The inverse map from pairs of antichains to pairs of ideals, defined for all pairs of sets. -/
private noncomputable def edgePsi (AB : Set P × Set P) : Set P × Set P :=
  (edgeDown AB.1 \ edgeRemoved AB.1 AB.2, edgeDown AB.1)

private theorem edgeMax_subset (T : Set P) : edgeMax T ⊆ T := by
  intro x hx
  exact hx.1

private theorem edgeMin_subset (T : Set P) : edgeMin T ⊆ T := by
  intro x hx
  exact hx.1

private theorem edgeMax_antichain (T : Set P) :
    IsAntichain (· ≤ ·) (edgeMax T) := by
  intro x hx y hy hne hxy
  exact hne (hx.2 y hy.1 hxy).symm

private theorem edgeMin_antichain (T : Set P) :
    IsAntichain (· ≤ ·) (edgeMin T) := by
  intro x hx y hy hne hxy
  exact hne (hy.2 x hx.1 hxy)

private theorem edgeMax_of_subsingleton {T : Set P} (hT : T.Subsingleton) :
    edgeMax T = T := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, fun y hy _ => hT hy hx⟩

private theorem edgeMax_nonempty [Fintype P] {T : Set P} (hT : T.Nonempty) :
    (edgeMax T).Nonempty := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨m, hm, _, hmmax⟩ := (finite_set_extrema T.toFinite hx).1
  exact ⟨m, hm, hmmax⟩

private theorem edgeMin_nonempty [Fintype P] {T : Set P} (hT : T.Nonempty) :
    (edgeMin T).Nonempty := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨m, hm, _, hmmin⟩ := (finite_set_extrema T.toFinite hx).2
  exact ⟨m, hm, hmmin⟩

/-- Maximal elements split into those in the difference and the common part. -/
private theorem edgeMax_lower_difference {I J : Set P}
    (hI : IsLowerSet I) (hIJ : I ⊆ J) :
    edgeMax J = edgeMax (J \ I) ∪ (edgeMax I ∩ edgeMax J) := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hxI : x ∈ I
    · right
      refine ⟨⟨hxI, ?_⟩, hx⟩
      intro y hy hxy
      exact hx.2 y (hIJ hy) hxy
    · left
      exact ⟨⟨hx.1, hxI⟩, fun y hy hxy => hx.2 y hy.1 hxy⟩
  · intro hx
    rcases hx with hx | hx
    · refine ⟨hx.1.1, ?_⟩
      intro y hy hxy
      have hyI : y ∉ I := by
        intro hyI
        exact hx.1.2 (hI hxy hyI)
      exact hx.2 y ⟨hy, hyI⟩ hxy
    · exact hx.2

/-- The extremal difference elements avoid the common maximal part. -/
private theorem edge_extrema_common_disjoint (I J : Set P) :
    Disjoint (edgeMax (J \ I)) (edgeMax I ∩ edgeMax J) ∧
    Disjoint (edgeMin (J \ I)) (edgeMax I ∩ edgeMax J) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro x hx hc
    exact hx.1.2 hc.1.1
  · apply Set.disjoint_left.mpr
    intro x hx hc
    exact hx.1.2 hc.1.1

/-- A common minimum and maximum would be an isolated point. -/
private theorem edgeMax_min_disjoint {D : Set P}
    (hD : EdgeConnected D) (hns : ¬ D.Subsingleton) :
    Disjoint (edgeMax D) (edgeMin D) := by
  apply Set.disjoint_left.mpr
  intro x hxmax hxmin
  apply hns
  have hiso : ∀ y ∈ D, x ≤ y ∨ y ≤ x → y = x := by
    intro y hy hxy
    exact hxy.elim (hxmax.2 y hy) (hxmin.2 y hy)
  obtain ⟨c, hc⟩ := edgeConnected_constant hD (fun y => y = x) (by
    intro a ha b hb hab
    apply propext
    constructor
    · intro hax
      subst a
      exact hiso b hb hab
    · intro hbx
      subst b
      exact hiso a ha (hab.elim Or.inr Or.inl))
  have hcTrue : c := by
    rw [← hc x hxmax.1]
  intro y hy z hz
  have hyx : y = x := by
    rw [hc y hy]
    exact hcTrue
  have hzx : z = x := by
    rw [hc z hz]
    exact hcTrue
  exact hyx.trans hzx.symm

private theorem edgeExtra_subset (D : Set P) : edgeExtra D ⊆ D := by
  classical
  unfold edgeExtra
  split_ifs with hs
  · exact Set.empty_subset _
  · exact edgeMin_subset D

private theorem edgeExtra_antichain (D : Set P) :
    IsAntichain (· ≤ ·) (edgeExtra D) := by
  classical
  unfold edgeExtra
  split_ifs with hs
  · intro x hx
    exact False.elim hx
  · exact edgeMin_antichain D

private theorem edgeExtra_disjoint_max {I J : Set P}
    (hI : IsLowerSet I) (hIJ : I ⊆ J)
    (hD : EdgeConnected (J \ I)) :
    Disjoint (edgeExtra (J \ I)) (edgeMax J) := by
  classical
  by_cases hs : (J \ I).Subsingleton
  · simp [edgeExtra, hs]
  · rw [show edgeExtra (J \ I) = edgeMin (J \ I) by
      simp only [edgeExtra, if_neg hs]]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [edgeMax_lower_difference hI hIJ] at hy
    rcases hy with hy | hy
    · exact (Set.disjoint_left.mp (edgeMax_min_disjoint hD hs)) hy hx
    · exact hx.1.2 hy.1.1

/-- The two directed differences of the forward image. -/
private theorem edgePhi_differences {I J : Set P}
    (hI : IsLowerSet I) (hIJ : I ⊆ J)
    (hD : EdgeConnected (J \ I)) :
    (edgePhi (I, J)).1 \ (edgePhi (I, J)).2 = edgeMax (J \ I) ∧
    (edgePhi (I, J)).2 \ (edgePhi (I, J)).1 = edgeExtra (J \ I) := by
  have hmax := edgeMax_lower_difference hI hIJ
  have hdisj := edgeExtra_disjoint_max hI hIJ hD
  have hMaxDJ : edgeMax (J \ I) ⊆ edgeMax J := by
    intro x hx
    rw [hmax]
    exact Or.inl hx
  change
    edgeMax J \ (edgeExtra (J \ I) ∪ (edgeMax I ∩ edgeMax J)) =
        edgeMax (J \ I) ∧
    (edgeExtra (J \ I) ∪ (edgeMax I ∩ edgeMax J)) \ edgeMax J =
        edgeExtra (J \ I)
  constructor
  · ext x
    constructor
    · intro hx
      have hx' : x ∈ edgeMax (J \ I) ∪ (edgeMax I ∩ edgeMax J) := by
        rw [← hmax]
        exact hx.1
      rcases hx' with hx' | hx'
      · exact hx'
      · exact False.elim (hx.2 (Or.inr hx'))
    · intro hx
      refine ⟨hMaxDJ hx, ?_⟩
      intro hb
      rcases hb with he | hc
      · exact (Set.disjoint_left.mp hdisj) he (hMaxDJ hx)
      · exact hx.1.2 hc.1.1
  · ext x
    constructor
    · intro hx
      rcases hx.1 with he | hc
      · exact he
      · exact False.elim (hx.2 hc.2)
    · intro he
      exact ⟨Or.inl he, fun ha => (Set.disjoint_left.mp hdisj) he ha⟩

/-- The second component of the forward image is an antichain. -/
private theorem edgePhi_second_antichain {I J : Set P}
    (hI : IsLowerSet I) :
    IsAntichain (· ≤ ·) (edgePhi (I, J)).2 := by
  change IsAntichain (· ≤ ·)
    (edgeExtra (J \ I) ∪ (edgeMax I ∩ edgeMax J))
  intro x hx y hy hne hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact edgeExtra_antichain (J \ I) hx hy hne hxy
  · have hxD := edgeExtra_subset (J \ I) hx
    exact hxD.2 (hI hxy hy.1.1)
  · have hyD := edgeExtra_subset (J \ I) hy
    have hyx : y = x := hx.2.2 y hyD.1 hxy
    apply hyD.2
    simpa only [hyx] using hx.1.1
  · exact edgeMax_antichain J hx.2 hy.2 hne hxy

/-- Extremal elements retain the connectivity of a finite set. -/
private theorem edge_extrema_connected [Fintype P] {D : Set P}
    (hD : EdgeConnected D) :
    EdgeConnected (edgeMax D ∪ edgeMin D) := by
  classical
  have hSD : edgeMax D ∪ edgeMin D ⊆ D := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := edgeMax_nonempty hD.1
    exact ⟨m, Or.inl hm⟩
  · intro S₁ S₂ hsplit h₁ h₂ _hdisj hsep
    have hS₁ : S₁ ⊆ edgeMax D ∪ edgeMin D := by
      intro x hx
      rw [hsplit]
      exact Or.inl hx
    have hS₂ : S₂ ⊆ edgeMax D ∪ edgeMin D := by
      intro x hx
      rw [hsplit]
      exact Or.inr hx
    have hpart :
        ∀ x ∈ edgeMax D ∪ edgeMin D,
          ∀ y ∈ edgeMax D ∪ edgeMin D,
            x ≤ y ∨ y ≤ x → (x ∈ S₁ ↔ y ∈ S₁) := by
      intro x hx y hy hxy
      have hxparts : x ∈ S₁ ∪ S₂ := by
        rw [← hsplit]
        exact hx
      have hyparts : y ∈ S₁ ∪ S₂ := by
        rw [← hsplit]
        exact hy
      constructor
      · intro hx₁
        rcases hyparts with hy₁ | hy₂
        · exact hy₁
        · exact False.elim
            (hxy.elim (hsep x hx₁ y hy₂).1 (hsep x hx₁ y hy₂).2)
      · intro hy₁
        rcases hxparts with hx₁ | hx₂
        · exact hx₁
        · exact False.elim
            (hxy.elim (hsep y hy₁ x hx₂).2 (hsep y hy₁ x hx₂).1)
    let g : P → Prop := fun d => ∃ s ∈ S₁, s ≤ d ∨ d ≤ s
    have hg :
        ∀ d ∈ D, ∀ m ∈ edgeMin D, m ≤ d →
          (g d ↔ m ∈ S₁) := by
      intro d hd m hm hmd
      constructor
      · rintro ⟨s, hs, hcomp⟩
        have hsS : s ∈ edgeMax D ∪ edgeMin D := hS₁ hs
        have hmS : m ∈ edgeMax D ∪ edgeMin D := Or.inr hm
        rcases hcomp with hsd | hds
        · obtain ⟨M, hM, hdM, hMmax⟩ :=
            (finite_set_extrema D.toFinite hd).1
          have hMS : M ∈ edgeMax D ∪ edgeMin D := Or.inl ⟨hM, hMmax⟩
          have hM₁ : M ∈ S₁ :=
            (hpart s hsS M hMS (Or.inl (hsd.trans hdM))).mp hs
          exact (hpart m hmS M hMS (Or.inl (hmd.trans hdM))).mpr hM₁
        · exact (hpart m hmS s hsS (Or.inl (hmd.trans hds))).mpr hs
      · intro hm₁
        exact ⟨m, hm₁, Or.inl hmd⟩
    obtain ⟨c, hc⟩ := edgeConnected_constant hD g (by
      intro x hx y hy hxy
      apply propext
      rcases hxy with hxy | hyx
      · obtain ⟨m, hm, hmx, hmmin⟩ :=
          (finite_set_extrema D.toFinite hx).2
        exact (hg x hx m ⟨hm, hmmin⟩ hmx).trans
          (hg y hy m ⟨hm, hmmin⟩ (hmx.trans hxy)).symm
      · obtain ⟨m, hm, hmy, hmmin⟩ :=
          (finite_set_extrema D.toFinite hy).2
        exact (hg x hx m ⟨hm, hmmin⟩ (hmy.trans hyx)).trans
          (hg y hy m ⟨hm, hmmin⟩ hmy).symm)
    obtain ⟨s₁, hs₁⟩ := h₁
    obtain ⟨s₂, hs₂⟩ := h₂
    have hcTrue : c := by
      rw [← hc s₁ (hSD (hS₁ hs₁))]
      exact ⟨s₁, hs₁, Or.inl le_rfl⟩
    have hgs₂ : g s₂ := by
      rw [hc s₂ (hSD (hS₂ hs₂))]
      exact hcTrue
    obtain ⟨s, hs, hcomp⟩ := hgs₂
    exact hcomp.elim (hsep s hs s₂ hs₂).1 (hsep s hs s₂ hs₂).2

/-- The downward closure is a lower set. -/
private theorem edgeDown_lower (A : Set P) :
    IsLowerSet (edgeDown A) := by
  intro x y hxy hy
  obtain ⟨a, ha, hya⟩ := hy
  exact ⟨a, ha, hxy.trans hya⟩

/-- An antichain is the set of maxima of its downward closure. -/
private theorem edgeMax_down {A : Set P}
    (hA : IsAntichain (· ≤ ·) A) :
    edgeMax (edgeDown A) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := hx.1
    have hax : a = x := hx.2 a ⟨a, ha, le_rfl⟩ hxa
    simpa only [hax] using ha
  · intro hx
    refine ⟨⟨x, hx, le_rfl⟩, ?_⟩
    intro y hy hxy
    obtain ⟨a, ha, hya⟩ := hy
    have hxa : x = a :=
      antichain_eq_of_comparable hA hx ha (Or.inl (hxy.trans hya))
    apply le_antisymm ?_ hxy
    simpa only [← hxa] using hya

private theorem edgeDown_max [Fintype P] {J : Set P}
    (hJ : IsLowerSet J) :
    edgeDown (edgeMax J) = J := by
  ext x
  constructor
  · rintro ⟨a, ha, hxa⟩
    exact hJ hxa ha.1
  · intro hx
    obtain ⟨m, hm, hxm, hmmax⟩ :=
      (finite_set_extrema J.toFinite hx).1
    exact ⟨m, ⟨hm, hmmax⟩, hxm⟩

/-- The forward image has the required orientation. -/
private theorem edgePhi_orientation [Fintype P] {I J : Set P}
    (hI : IsLowerSet I) (hIJ : I ⊆ J)
    (hD : EdgeConnected (J \ I)) :
    EdgeOrientation (edgePhi (I, J)).1 (edgePhi (I, J)).2 := by
  have hdiff := edgePhi_differences hI hIJ hD
  have hdisj := edgeExtra_disjoint_max hI hIJ hD
  have hMaxDJ : edgeMax (J \ I) ⊆ edgeMax J := by
    intro x hx
    rw [edgeMax_lower_difference hI hIJ]
    exact Or.inl hx
  unfold EdgeOrientation
  rw [hdiff.1, hdiff.2]
  refine ⟨edgeMax_nonempty hD.1, ?_⟩
  intro a ha b hb hcomp
  have hbD := edgeExtra_subset (J \ I) hb
  have hba : b ≤ a := by
    rcases hcomp with hab | hba
    · exact (ha.2 b hbD hab).le
    · exact hba
  apply lt_of_le_of_ne hba
  intro hbeq
  apply (Set.disjoint_left.mp hdisj) hb
  simpa only [hbeq] using hMaxDJ ha

/-- The forward map takes order-edge data to chain-edge data. -/
private theorem edgePhi_valid [Fintype P] (e : OrderEdgeData P) :
    IsAntichain (· ≤ ·) (edgePhi e.1).1 ∧
    IsAntichain (· ≤ ·) (edgePhi e.1).2 ∧
    EdgeConnected
      (((edgePhi e.1).1 \ (edgePhi e.1).2) ∪
        ((edgePhi e.1).2 \ (edgePhi e.1).1)) ∧
    EdgeOrientation (edgePhi e.1).1 (edgePhi e.1).2 := by
  classical
  rcases e with ⟨⟨I, J⟩, hI, hJ, hIJ, hD⟩
  have hdiff := edgePhi_differences hI hIJ.1 hD
  refine ⟨edgeMax_antichain J, edgePhi_second_antichain hI, ?_,
    edgePhi_orientation hI hIJ.1 hD⟩
  rw [hdiff.1, hdiff.2]
  by_cases hs : (J \ I).Subsingleton
  · simpa only [edgeExtra, if_pos hs, edgeMax_of_subsingleton hs,
      Set.union_empty] using hD
  · simpa only [edgeExtra, if_neg hs] using edge_extrema_connected hD

private theorem edge_difference_from_min [Fintype P] {I J : Set P}
    (hI : IsLowerSet I) :
    {x ∈ J | ∃ b ∈ edgeMin (J \ I), b ≤ x} = J \ I := by
  ext x
  constructor
  · rintro ⟨hxJ, b, hb, hbx⟩
    refine ⟨hxJ, ?_⟩
    intro hxI
    exact hb.1.2 (hI hbx hxI)
  · intro hx
    obtain ⟨m, hm, hmx, hmmin⟩ :=
      (finite_set_extrema (J \ I).toFinite hx).2
    exact ⟨hx.1, m, ⟨hm, hmmin⟩, hmx⟩

private theorem edgeRemoved_phi [Fintype P] {I J : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J) (hIJ : I ⊆ J)
    (hD : EdgeConnected (J \ I)) :
    edgeRemoved (edgePhi (I, J)).1 (edgePhi (I, J)).2 = J \ I := by
  classical
  have hdiff := edgePhi_differences hI hIJ hD
  have hdown : edgeDown (edgePhi (I, J)).1 = J := edgeDown_max hJ
  unfold edgeRemoved
  rw [hdiff.2, hdown]
  by_cases hs : (J \ I).Subsingleton
  · have hE : edgeExtra (J \ I) = ∅ := by
      simp only [edgeExtra, if_pos hs]
    rw [hE, if_neg (show ¬ (∅ : Set P).Nonempty by simp),
      hdiff.1, edgeMax_of_subsingleton hs]
  · have hE : edgeExtra (J \ I) = edgeMin (J \ I) := by
      simp only [edgeExtra, if_neg hs]
    rw [hE, if_pos (edgeMin_nonempty hD.1)]
    exact edge_difference_from_min hI

/-- The inverse map recovers the original order-edge pair. -/
private theorem edgePsi_phi [Fintype P] (e : OrderEdgeData P) :
    edgePsi (edgePhi e.1) = e.1 := by
  classical
  rcases e with ⟨⟨I, J⟩, hI, hJ, hIJ, hD⟩
  have hdown : edgeDown (edgePhi (I, J)).1 = J := edgeDown_max hJ
  have hremoved := edgeRemoved_phi hI hJ hIJ.1 hD
  have hrest : J \ (J \ I) = I := by
    ext x
    constructor
    · rintro ⟨hxJ, hxnot⟩
      by_contra hxI
      exact hxnot ⟨hxJ, hxI⟩
    · intro hx
      exact ⟨hIJ.1 hx, fun hd => hd.2 hx⟩
  change
    (edgeDown (edgePhi (I, J)).1 \
        edgeRemoved (edgePhi (I, J)).1 (edgePhi (I, J)).2,
      edgeDown (edgePhi (I, J)).1) = (I, J)
  rw [hremoved, hdown, hrest]

/-- An isolated element of a connected set is its only element. -/
private theorem edgeConnected_eq_of_isolated {S : Set P}
    (hS : EdgeConnected S) {p : P} (hp : p ∈ S)
    (hiso : ∀ y ∈ S, p ≤ y ∨ y ≤ p → y = p) :
    ∀ y ∈ S, y = p := by
  obtain ⟨c, hc⟩ := edgeConnected_constant hS (fun y => y = p) (by
    intro a ha b hb hab
    apply propext
    constructor
    · intro hap
      subst a
      exact hiso b hb hab
    · intro hbp
      subst b
      exact hiso a ha (hab.elim Or.inr Or.inl))
  have hcTrue : c := by
    rw [← hc p hp]
  intro y hy
  rw [hc y hy]
  exact hcTrue

/-- Each element has a comparison with the other nonempty side. -/
private theorem edge_chain_neighbor {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hBne : (B \ A).Nonempty)
    {a : P} (ha : a ∈ A \ B) :
    ∃ b ∈ B \ A, a ≤ b ∨ b ≤ a := by
  classical
  by_contra hn
  have hiso :
      ∀ y ∈ (A \ B) ∪ (B \ A), a ≤ y ∨ y ≤ a → y = a := by
    intro y hy hcomp
    rcases hy with hy | hy
    · exact (antichain_eq_of_comparable hA ha.1 hy.1 hcomp).symm
    · exact False.elim (hn ⟨y, hy, hcomp⟩)
  obtain ⟨b, hb⟩ := hBne
  have hba : b = a :=
    edgeConnected_eq_of_isolated hS (Or.inl ha) hiso b (Or.inr hb)
  exact hb.2 (by simpa only [hba] using ha.1)

private theorem edge_diff_empty_of_not_nonempty {A B : Set P}
    (hN : ¬ (B \ A).Nonempty) :
    B \ A = ∅ := by
  ext x
  constructor
  · intro hx
    exact hN ⟨x, hx⟩
  · intro hx
    exact False.elim hx

private theorem edgeRemoved_subset_down (A B : Set P) :
    edgeRemoved A B ⊆ edgeDown A := by
  classical
  unfold edgeRemoved
  split_ifs with hN
  · intro x hx
    exact hx.1
  · intro x hx
    exact ⟨x, hx.1, le_rfl⟩

/-- On `A`, exactly the elements outside `B` are removed. -/
private theorem edgeRemoved_hits_A {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B)
    {a : P} (ha : a ∈ A) :
    a ∈ edgeRemoved A B ↔ a ∉ B := by
  classical
  unfold edgeRemoved
  split_ifs with hN
  · constructor
    · rintro ⟨_, b, hb, hba⟩ haB
      have hbeq : b = a :=
        antichain_eq_of_comparable hB hb.1 haB (Or.inl hba)
      exact hb.2 (by simpa only [hbeq] using ha)
    · intro haB
      obtain ⟨b, hb, hcomp⟩ :=
        edge_chain_neighbor hA hS hN (show a ∈ A \ B from ⟨ha, haB⟩)
      have hba : b < a := hO.2 a ⟨ha, haB⟩ b hb hcomp
      exact ⟨⟨a, ha, le_rfl⟩, b, hb, hba.le⟩
  · constructor
    · exact fun hx => hx.2
    · exact fun haB => ⟨ha, haB⟩

/-- Every element of `B \ A` belongs to the removed region. -/
private theorem edgeRemoved_contains_N {A B : Set P}
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B) :
    B \ A ⊆ edgeRemoved A B := by
  classical
  intro b hb
  have hS' : EdgeConnected ((B \ A) ∪ (A \ B)) := by
    rw [Set.union_comm]
    exact hS
  obtain ⟨a, ha, hcomp⟩ := edge_chain_neighbor hB hS' hO.1 hb
  have hba : b < a :=
    hO.2 a ha b hb (hcomp.elim Or.inr Or.inl)
  rw [edgeRemoved, if_pos (show (B \ A).Nonempty from ⟨b, hb⟩)]
  exact ⟨⟨a, ha.1, hba.le⟩, b, hb, le_rfl⟩

private theorem edgeRemoved_contains_symm {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B) :
    (A \ B) ∪ (B \ A) ⊆ edgeRemoved A B := by
  intro x hx
  rcases hx with hx | hx
  · exact (edgeRemoved_hits_A hA hB hS hO hx.1).mpr hx.2
  · exact edgeRemoved_contains_N hB hS hO hx

/-- The first component of the inverse map is a lower set. -/
private theorem edgePsi_first_lower {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) :
    IsLowerSet (edgeDown A \ edgeRemoved A B) := by
  classical
  intro y x hxy hy
  refine ⟨edgeDown_lower A hxy hy.1, ?_⟩
  intro hxR
  by_cases hN : (B \ A).Nonempty
  · have hxR' :
        x ∈ edgeDown A ∧ ∃ b ∈ B \ A, b ≤ x := by
      simpa only [edgeRemoved, if_pos hN, Set.mem_setOf_eq] using hxR
    obtain ⟨_, b, hb, hbx⟩ := hxR'
    apply hy.2
    rw [edgeRemoved, if_pos hN]
    exact ⟨hy.1, b, hb, hbx.trans hxy⟩
  · have hxR' : x ∈ A \ B := by
      simpa only [edgeRemoved, if_neg hN] using hxR
    have hxmax : x ∈ edgeMax (edgeDown A) := by
      rw [edgeMax_down hA]
      exact hxR'.1
    have hyx : y = x := hxmax.2 y hy.1 hxy
    apply hy.2
    simpa only [hyx] using hxR

/-- The difference of the reconstructed ideals is the removed region. -/
private theorem edgeDown_diff_removed (A B : Set P) :
    edgeDown A \ (edgeDown A \ edgeRemoved A B) = edgeRemoved A B := by
  classical
  ext x
  constructor
  · rintro ⟨hxJ, hxnot⟩
    by_contra hxR
    exact hxnot ⟨hxJ, hxR⟩
  · intro hxR
    exact ⟨edgeRemoved_subset_down A B hxR, fun hx => hx.2 hxR⟩

/-- Comparable elements of a separated splitting lie in the same part. -/
private theorem edge_split_membership {S S₁ S₂ : Set P}
    (hsplit : S = S₁ ∪ S₂)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ x ≤ y ∧ ¬ y ≤ x)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y ∨ y ≤ x) :
    x ∈ S₁ ↔ y ∈ S₁ := by
  have hxparts : x ∈ S₁ ∪ S₂ := by
    rw [← hsplit]
    exact hx
  have hyparts : y ∈ S₁ ∪ S₂ := by
    rw [← hsplit]
    exact hy
  constructor
  · intro hx₁
    rcases hyparts with hy₁ | hy₂
    · exact hy₁
    · exact False.elim
        (hxy.elim (hsep x hx₁ y hy₂).1 (hsep x hx₁ y hy₂).2)
  · intro hy₁
    rcases hxparts with hx₁ | hx₂
    · exact hx₁
    · exact False.elim
        (hxy.elim (hsep y hy₁ x hx₂).2 (hsep y hy₁ x hx₂).1)

/-- The removed region is connected. -/
private theorem edgeRemoved_connected {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B) :
    EdgeConnected (edgeRemoved A B) := by
  classical
  by_cases hN : (B \ A).Nonempty
  · have hSR := edgeRemoved_contains_symm hA hB hS hO
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hO.1
      exact ⟨a, hSR (Or.inl ha)⟩
    · intro R₁ R₂ hsplit h₁ h₂ hdisj hsep
      obtain ⟨c, hc⟩ :=
        edgeConnected_constant hS (fun x : P => x ∈ R₁) (by
          intro x hx y hy hxy
          exact propext
            (edge_split_membership hsplit hsep (hSR hx) (hSR hy) hxy))
      have hconst :
          ∀ d ∈ edgeRemoved A B, (d ∈ R₁) = c := by
        intro d hd
        have hd' :
            d ∈ edgeDown A ∧ ∃ b ∈ B \ A, b ≤ d := by
          simpa only [edgeRemoved, if_pos hN, Set.mem_setOf_eq] using hd
        obtain ⟨_, b, hb, hbd⟩ := hd'
        have heq : (b ∈ R₁) = (d ∈ R₁) :=
          propext
            (edge_split_membership hsplit hsep
              (hSR (Or.inr hb)) hd (Or.inl hbd))
        exact heq.symm.trans (hc b (Or.inr hb))
      obtain ⟨x, hx⟩ := h₁
      obtain ⟨y, hy⟩ := h₂
      have hxR : x ∈ edgeRemoved A B := by
        rw [hsplit]
        exact Or.inl hx
      have hyR : y ∈ edgeRemoved A B := by
        rw [hsplit]
        exact Or.inr hy
      have hcTrue : c := by
        rw [← hconst x hxR]
        exact hx
      have hy₁ : y ∈ R₁ := by
        rw [hconst y hyR]
        exact hcTrue
      exact (Set.disjoint_left.mp hdisj) hy₁ hy
  · have hNempty : B \ A = ∅ := edge_diff_empty_of_not_nonempty hN
    have hR : edgeRemoved A B = A \ B := by
      simp only [edgeRemoved, if_neg hN]
    rw [hR]
    simpa only [hNempty, Set.union_empty] using hS

/-- The extra set is exactly `B \ A`. -/
private theorem edgeRemoved_extra {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B) :
    edgeExtra (edgeRemoved A B) = B \ A := by
  classical
  by_cases hN : (B \ A).Nonempty
  · have hNR : B \ A ⊆ edgeRemoved A B :=
      edgeRemoved_contains_N hB hS hO
    have hmin : edgeMin (edgeRemoved A B) = B \ A := by
      ext x
      constructor
      · intro hx
        have hx' :
            x ∈ edgeDown A ∧ ∃ b ∈ B \ A, b ≤ x := by
          simpa only [edgeRemoved, if_pos hN, Set.mem_setOf_eq] using hx.1
        obtain ⟨_, b, hb, hbx⟩ := hx'
        have hbeq : b = x := hx.2 b (hNR hb) hbx
        simpa only [hbeq] using hb
      · intro hx
        refine ⟨hNR hx, ?_⟩
        intro y hy hyx
        have hy' :
            y ∈ edgeDown A ∧ ∃ b ∈ B \ A, b ≤ y := by
          simpa only [edgeRemoved, if_pos hN, Set.mem_setOf_eq] using hy
        obtain ⟨_, b, hb, hby⟩ := hy'
        have hbx : b = x :=
          antichain_eq_of_comparable hB hb.1 hx.1
            (Or.inl (hby.trans hyx))
        apply le_antisymm hyx
        simpa only [hbx] using hby
    have hns : ¬ (edgeRemoved A B).Subsingleton := by
      intro hs
      obtain ⟨a, ha, b, hb, hcomp⟩ :=
        edgeConnected_cross_comparison hS hO.1 hN
      have hba : b < a := hO.2 a ha b hb hcomp
      have haR : a ∈ edgeRemoved A B :=
        (edgeRemoved_hits_A hA hB hS hO ha.1).mpr ha.2
      have hab : a = b := hs haR (hNR hb)
      exact hba.ne hab.symm
    simpa only [edgeExtra, if_neg hns] using hmin
  · have hNempty : B \ A = ∅ := edge_diff_empty_of_not_nonempty hN
    have hS' : EdgeConnected (A \ B) := by
      simpa only [hNempty, Set.union_empty] using hS
    have hanti : IsAntichain (· ≤ ·) (A \ B) := by
      intro x hx y hy hne hxy
      exact hA hx.1 hy.1 hne hxy
    have hsub : (edgeRemoved A B).Subsingleton := by
      rw [show edgeRemoved A B = A \ B by
        simp only [edgeRemoved, if_neg hN]]
      exact edgeConnected_antichain_subsingleton hS' hanti
    simp only [edgeExtra, if_pos hsub, hNempty]

/-- The common maximal elements are the intersection of the antichains. -/
private theorem edge_common_max_reconstruction {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hS : EdgeConnected ((A \ B) ∪ (B \ A)))
    (hO : EdgeOrientation A B) :
    edgeMax (edgeDown A \ edgeRemoved A B) ∩ edgeMax (edgeDown A) =
      A ∩ B := by
  classical
  ext x
  constructor
  · intro hx
    have hxA : x ∈ A := by
      rw [← edgeMax_down hA]
      exact hx.2
    refine ⟨hxA, ?_⟩
    by_contra hxB
    exact hx.1.1.2 ((edgeRemoved_hits_A hA hB hS hO hxA).mpr hxB)
  · intro hx
    have hxmax : x ∈ edgeMax (edgeDown A) := by
      rw [edgeMax_down hA]
      exact hx.1
    have hxI : x ∈ edgeDown A \ edgeRemoved A B := by
      refine ⟨hxmax.1, ?_⟩
      intro hxR
      exact ((edgeRemoved_hits_A hA hB hS hO hx.1).mp hxR) hx.2
    refine ⟨⟨hxI, ?_⟩, hxmax⟩
    intro y hy hxy
    exact hxmax.2 y hy.1 hxy

/-- The inverse map takes chain-edge data to order-edge data. -/
private theorem edgePsi_valid [Fintype P] (e : ChainEdgeData P) :
    IsLowerSet (edgePsi e.1).1 ∧
    IsLowerSet (edgePsi e.1).2 ∧
    (edgePsi e.1).1 ⊂ (edgePsi e.1).2 ∧
    EdgeConnected ((edgePsi e.1).2 \ (edgePsi e.1).1) := by
  classical
  rcases e with ⟨⟨A, B⟩, hA, hB, hS, hO⟩
  change
    IsLowerSet (edgeDown A \ edgeRemoved A B) ∧
    IsLowerSet (edgeDown A) ∧
    (edgeDown A \ edgeRemoved A B) ⊂ edgeDown A ∧
    EdgeConnected (edgeDown A \ (edgeDown A \ edgeRemoved A B))
  refine ⟨edgePsi_first_lower hA, edgeDown_lower A, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact hx.1
    · intro hback
      obtain ⟨a, ha⟩ := hO.1
      have haJ : a ∈ edgeDown A := ⟨a, ha.1, le_rfl⟩
      have haI := hback haJ
      exact haI.2 ((edgeRemoved_hits_A hA hB hS hO ha.1).mpr ha.2)
  · rw [edgeDown_diff_removed]
    exact edgeRemoved_connected hA hB hS hO

/-- The forward map recovers the original chain-edge pair. -/
private theorem edgePhi_psi [Fintype P] (e : ChainEdgeData P) :
    edgePhi (edgePsi e.1) = e.1 := by
  classical
  rcases e with ⟨⟨A, B⟩, hA, hB, hS, hO⟩
  change
    (edgeMax (edgeDown A),
      edgeExtra (edgeDown A \ (edgeDown A \ edgeRemoved A B)) ∪
        (edgeMax (edgeDown A \ edgeRemoved A B) ∩
          edgeMax (edgeDown A))) = (A, B)
  rw [edgeDown_diff_removed,
    edge_common_max_reconstruction hA hB hS hO,
    edgeMax_down hA, edgeRemoved_extra hA hB hS hO]
  apply Prod.ext
  · rfl
  · ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.2
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨hxA, hx⟩
      · exact Or.inl ⟨hx, hxA⟩

end EdgeMaps

/-- Simultaneous maximizers of finitely many functionals are exposed by
their sum, provided they have a common maximizing point. -/
private theorem edge_face_of_finite_maximizers
    {P : Type u} [Fintype P] {κ : Type*} [Fintype κ]
    {Q : Set (P → ℝ)}
    (l : κ → (P → ℝ) →L[ℝ] ℝ) (v : P → ℝ)
    (hv : v ∈ Q)
    (hle : ∀ i, ∀ z ∈ Q, l i z ≤ l i v) :
    IsFace Q {z ∈ Q | ∀ i, l i z = l i v} := by
  classical
  refine ⟨⟨v, hv, fun _ => rfl⟩, ?_⟩
  intro _hne
  refine ⟨∑ i, l i, ?_⟩
  ext z
  simp only [FunLike.coe_sum, Finset.sum_apply, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hz, heq⟩
    refine ⟨hz, ?_⟩
    intro y hy
    apply Finset.sum_le_sum
    intro i _hi
    calc
      l i y ≤ l i v := hle i y hy
      _ = l i z := (heq i).symm
  · rintro ⟨hz, hmax⟩
    refine ⟨hz, ?_⟩
    have hterm : ∀ i ∈ Finset.univ, l i z ≤ l i v :=
      fun i _ => hle i z hz
    have hsum : (∑ i, l i z) = ∑ i, l i v :=
      le_antisymm (Finset.sum_le_sum hterm) (hmax v hv)
    have heq := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum
    intro i
    exact heq i (Finset.mem_univ i)

private theorem edge_orderPolytopeHL_convex
    {P : Type u} [Fintype P] [PartialOrder P] :
    Convex ℝ (orderPolytopeHL P) := by
  intro v hv w hw a b ha hb hab
  constructor
  · intro p
    change 0 ≤ a * v p + b * w p ∧ a * v p + b * w p ≤ 1
    constructor
    · exact add_nonneg (mul_nonneg ha (hv.1 p).1)
        (mul_nonneg hb (hw.1 p).1)
    · calc
        a * v p + b * w p ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hv.1 p).2 ha)
            (mul_le_mul_of_nonneg_left (hw.1 p).2 hb)
        _ = 1 := by simpa only [mul_one] using hab
  · intro p q hpq
    change a * v q + b * w q ≤ a * v p + b * w p
    exact add_le_add (mul_le_mul_of_nonneg_left (hv.2 p q hpq) ha)
      (mul_le_mul_of_nonneg_left (hw.2 p q hpq) hb)

/-- A connected ideal difference exposes a one-dimensional segment face. -/
private theorem order_segment_mem_faces_of_connected
    {P : Type u} [Fintype P] [PartialOrder P]
    {I J : Set P}
    (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hIJ : I ⊂ J) (hconn : EdgeConnected (J \ I)) :
    segment ℝ (setVector I) (setVector J) ∈
      faces (orderPolytopeHL P) 1 := by
  classical
  let l : (P ⊕ (P × P)) → (P → ℝ) →L[ℝ] ℝ :=
    fun i =>
      match i with
      | Sum.inl p =>
          if p ∈ I then
            (ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ)
          else if p ∉ J then
            -(ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ)
          else 0
      | Sum.inr pq =>
          if pq.1 ∈ J \ I ∧ pq.2 ∈ J \ I ∧ pq.1 ≤ pq.2 then
            (ContinuousLinearMap.proj pq.2 : (P → ℝ) →L[ℝ] ℝ) -
              (ContinuousLinearMap.proj pq.1 : (P → ℝ) →L[ℝ] ℝ)
          else 0
  have hle : ∀ i, ∀ z ∈ orderPolytopeHL P,
      l i z ≤ l i (setVector I) := by
    intro i z hz
    cases i with
    | inl p =>
        by_cases hpI : p ∈ I
        · simpa [l, hpI, setVector] using (hz.1 p).2
        · by_cases hpout : p ∉ J
          · simpa [l, hpI, hpout, setVector] using
              (neg_nonpos.mpr (hz.1 p).1)
          · simpa only [l, if_neg hpI, if_neg hpout,
              ContinuousLinearMap.zero_apply] using
              (le_rfl : (0 : ℝ) ≤ 0)
    | inr pq =>
        by_cases h : pq.1 ∈ J \ I ∧ pq.2 ∈ J \ I ∧ pq.1 ≤ pq.2
        · simp only [l, if_pos h]
          simpa [setVector, h.1.2, h.2.1.2] using
            (sub_nonpos.mpr (hz.2 pq.1 pq.2 h.2.2))
        · simpa only [l, if_neg h, ContinuousLinearMap.zero_apply] using
            (le_rfl : (0 : ℝ) ≤ 0)
  have hJmax : ∀ i, l i (setVector J) = l i (setVector I) := by
    intro i
    cases i with
    | inl p =>
        by_cases hpI : p ∈ I
        · have hpJ : p ∈ J := (le_of_lt hIJ) hpI
          simp [l, hpI, hpJ, setVector]
        · by_cases hpJ : p ∈ J <;> simp [l, hpI, hpJ, setVector]
    | inr pq =>
        by_cases h : pq.1 ∈ J \ I ∧ pq.2 ∈ J \ I ∧ pq.1 ≤ pq.2
        · simp only [l, if_pos h]
          simp [setVector, h.1.1, h.1.2, h.2.1.1, h.2.1.2]
        · simpa only [l, if_neg h, ContinuousLinearMap.zero_apply] using
            (rfl : (0 : ℝ) = 0)
  have hTface :
      IsFace (orderPolytopeHL P)
        {z ∈ orderPolytopeHL P | ∀ i, l i z = l i (setVector I)} :=
    edge_face_of_finite_maximizers l (setVector I)
      (lower_setVector_mem hI) hle
  have hT :
      {z ∈ orderPolytopeHL P | ∀ i, l i z = l i (setVector I)} =
        segment ℝ (setVector I) (setVector J) := by
    ext z
    constructor
    · intro hz
      have hzI : ∀ p ∈ I, z p = 1 := by
        intro p hp
        have ht := hz.2 (Sum.inl p)
        simpa [l, hp, setVector] using ht
      have hzout : ∀ p ∉ J, z p = 0 := by
        intro p hp
        have hpI : p ∉ I := fun hpI => hp ((le_of_lt hIJ) hpI)
        have ht := hz.2 (Sum.inl p)
        simpa [l, hpI, hp, setVector] using ht
      have hzD : ∀ p ∈ J \ I, ∀ q ∈ J \ I, p ≤ q → z p = z q := by
        intro p hp q hq hpq
        have h : p ∈ J \ I ∧ q ∈ J \ I ∧ p ≤ q :=
          ⟨hp, hq, hpq⟩
        have ht := hz.2 (Sum.inr (p, q))
        have ht' : z q - z p = 0 := by
          simp only [l, if_pos h] at ht
          simpa [setVector, hp.2, hq.2] using ht
        exact (sub_eq_zero.mp ht').symm
      obtain ⟨t, ht⟩ := edgeConnected_constant hconn z (by
        intro p hp q hq hpq
        rcases hpq with hpq | hqp
        · exact hzD p hp q hq hpq
        · exact (hzD q hq p hp hqp).symm)
      obtain ⟨d, hd⟩ := hconn.1
      have htbound : 0 ≤ t ∧ t ≤ 1 := by
        rw [← ht d hd]
        exact hz.1.1 d
      have hcomb : (1 - t) • setVector I + t • setVector J = z := by
        funext p
        change (1 - t) * setVector I p + t * setVector J p = z p
        by_cases hpI : p ∈ I
        · have hpJ : p ∈ J := (le_of_lt hIJ) hpI
          rw [hzI p hpI]
          simp [setVector, hpI, hpJ]
        · by_cases hpJ : p ∈ J
          · rw [ht p ⟨hpJ, hpI⟩]
            simp [setVector, hpI, hpJ]
          · rw [hzout p hpJ]
            simp [setVector, hpI, hpJ]
      exact ⟨1 - t, t, by linarith [htbound.2], htbound.1, by ring, hcomb⟩
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      have hzQ : a • setVector I + b • setVector J ∈ orderPolytopeHL P :=
        edge_orderPolytopeHL_convex
          (lower_setVector_mem hI) (lower_setVector_mem hJ) ha hb hab
      refine ⟨hcomb ▸ hzQ, ?_⟩
      intro i
      calc
        l i z = a • l i (setVector I) + b • l i (setVector J) := by
          rw [← hcomb, map_add, map_smul, map_smul]
        _ = (a + b) • l i (setVector I) := by
          rw [hJmax i, add_smul]
        _ = l i (setVector I) := by rw [hab, one_smul]
  constructor
  · simpa only [hT] using hTface
  · have hne : setVector J ≠ setVector I := by
      intro heq
      exact (ne_of_lt hIJ) (edge_setVector_injective heq).symm
    change Module.finrank ℝ
      (vectorSpan ℝ (segment ℝ (setVector I) (setVector J))) = 1
    rw [vectorSpan_segment]
    first
    | exact finrank_span_singleton (sub_ne_zero.mpr hne)
    | exact Module.finrank_span_singleton (sub_ne_zero.mpr hne)
    | exact FiniteDimensional.finrank_span_singleton (sub_ne_zero.mpr hne)

/-- Geometric classification of the one-dimensional order-polytope faces:
the segment endpoints are the indicators indexed by `OrderEdgeData`. -/
private theorem orderEdgeData_equiv (P : Type u) [Fintype P] [PartialOrder P] :
    Nonempty (↥(faces (orderPolytopeHL P) 1) ≃ OrderEdgeData P) := by
  classical
  let f : OrderEdgeData P → ↥(faces (orderPolytopeHL P) 1) :=
    fun d =>
      ⟨segment ℝ (setVector d.1.1) (setVector d.1.2),
        order_segment_mem_faces_of_connected
          d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2⟩
  have hf_inj : Function.Injective f := by
    intro d e hde
    have hseg :
        segment ℝ (setVector d.1.1) (setVector d.1.2) =
          segment ℝ (setVector e.1.1) (setVector e.1.2) :=
      congrArg Subtype.val hde
    have hIJ : d.1.1 ⊂ d.1.2 := d.2.2.2.1
    have hKL : e.1.1 ⊂ e.1.2 := e.2.2.2.1
    rcases edge_setVector_segment_eq_or_swap (ne_of_lt hIJ) hseg with
      hsame | hswap
    · exact Subtype.ext (Prod.ext hsame.1 hsame.2)
    · have hreverse : e.1.2 ⊆ e.1.1 := by
        rw [← hswap.1, ← hswap.2]
        exact le_of_lt hIJ
      exact False.elim ((not_le_of_gt hKL) hreverse)
  have hf_surj : Function.Surjective f := by
    intro F
    obtain ⟨I, J, hI, hJ, hIJ, hconn, hseg⟩ :=
      order_one_face_connected_segment F.2
    refine ⟨⟨(I, J), hI, hJ, hIJ, hconn⟩, ?_⟩
    apply Subtype.ext
    change segment ℝ (setVector I) (setVector J) = F.1
    exact hseg.symm
  exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

section ChainClassification

variable {P : Type u} [Fintype P] [PartialOrder P]

/-- Swapping membership in a separated part preserves the antichain property.
The common part of the two antichains is left unchanged. -/
private theorem chain_split_antichain_left
    {A B S₁ S₂ : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hsplit : (A \ B) ∪ (B \ A) = S₁ ∪ S₂)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ x ≤ y ∧ ¬ y ≤ x) :
    IsAntichain (· ≤ ·) ((A \ S₂) ∪ (B ∩ S₂)) := by
  have hcross : ∀ x ∈ A \ S₂, ∀ y ∈ B ∩ S₂,
      ¬ x ≤ y ∧ ¬ y ≤ x := by
    intro x hx y hy
    by_cases hxB : x ∈ B
    · have hne : x ≠ y := by
        intro heq
        apply hx.2
        rw [heq]
        exact hy.2
      exact ⟨hB hxB hy.1 hne, hB hy.1 hxB (Ne.symm hne)⟩
    · have hxD : x ∈ (A \ B) ∪ (B \ A) :=
        Or.inl ⟨hx.1, hxB⟩
      rw [hsplit] at hxD
      have hx₁ : x ∈ S₁ := hxD.resolve_right hx.2
      exact hsep x hx₁ y hy.2
  intro x hx y hy hne hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA hx.1 hy.1 hne hxy
  · exact (hcross x hx y hy).1 hxy
  · exact (hcross y hy x hx).2 hxy
  · exact hB hx.1 hy.1 hne hxy

/-- Swapping one part between two indicators preserves their sum. -/
private theorem setVector_swap_part (A B T : Set P) :
    setVector A + setVector B =
      setVector ((A \ T) ∪ (B ∩ T)) +
        setVector ((B \ T) ∪ (A ∩ T)) := by
  classical
  funext p
  by_cases hpA : p ∈ A <;>
    by_cases hpB : p ∈ B <;>
      by_cases hpT : p ∈ T <;>
        simp [setVector, hpA, hpB, hpT]

/-- A separated nontrivial splitting of the symmetric difference obstructs
a chain-polytope segment face. -/
private theorem chain_segment_not_face_of_split
    {A B S₁ S₂ : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hsplit : (A \ B) ∪ (B \ A) = S₁ ∪ S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ¬ IsFace (chainPolytopeHL P)
      (segment ℝ (setVector A) (setVector B)) := by
  let C : Set P := (A \ S₂) ∪ (B ∩ S₂)
  let E : Set P := (B \ S₂) ∪ (A ∩ S₂)
  have hCanti : IsAntichain (· ≤ ·) C :=
    chain_split_antichain_left hA hB hsplit hsep
  have hsplit' : (B \ A) ∪ (A \ B) = S₁ ∪ S₂ := by
    rw [Set.union_comm (B \ A) (A \ B)]
    exact hsplit
  have hEanti : IsAntichain (· ≤ ·) E :=
    chain_split_antichain_left hB hA hsplit' hsep
  have hCA : C ≠ A := by
    intro heq
    obtain ⟨p, hp⟩ := h₂
    have hpD : p ∈ (A \ B) ∪ (B \ A) := by
      rw [hsplit]
      exact Or.inr hp
    have hmem :
        ((p ∈ A ∧ p ∉ S₂) ∨ (p ∈ B ∧ p ∈ S₂)) ↔ p ∈ A := by
      change p ∈ C ↔ p ∈ A
      rw [heq]
    rcases hpD with hpD | hpD
    · rcases hmem.mpr hpD.1 with h | h
      · exact h.2 hp
      · exact hpD.2 h.1
    · exact hpD.2 (hmem.mp (Or.inr ⟨hpD.1, hp⟩))
  have hCB : C ≠ B := by
    intro heq
    obtain ⟨p, hp⟩ := h₁
    have hpnot : p ∉ S₂ :=
      fun hp₂ => Set.disjoint_left.mp hdisj hp hp₂
    have hpD : p ∈ (A \ B) ∪ (B \ A) := by
      rw [hsplit]
      exact Or.inl hp
    have hmem :
        ((p ∈ A ∧ p ∉ S₂) ∨ (p ∈ B ∧ p ∈ S₂)) ↔ p ∈ B := by
      change p ∈ C ↔ p ∈ B
      rw [heq]
    rcases hpD with hpD | hpD
    · exact hpD.2 (hmem.mp (Or.inl ⟨hpD.1, hpnot⟩))
    · rcases hmem.mpr hpD.1 with h | h
      · exact hpD.2 h.1
      · exact hpnot h.2
  have hCQ : setVector C ∈ chainPolytopeHL P := by
    rw [sec2_HL_chain_convention_proved P]
    exact setVector_antichain_mem hCanti
  have hEQ : setVector E ∈ chainPolytopeHL P := by
    rw [sec2_HL_chain_convention_proved P]
    exact setVector_antichain_mem hEanti
  have hneC : setVector C ≠ setVector A ∧ setVector C ≠ setVector B :=
    ⟨fun h => hCA (edge_setVector_injective h),
      fun h => hCB (edge_setVector_injective h)⟩
  exact edge_zeroOne_segment_not_face
    (setVector_zeroOne A) (setVector_zeroOne B)
    (setVector_zeroOne C) hCQ hEQ hneC
    (setVector_swap_part A B S₂)

/-- Distinct antichain endpoints of a chain-polytope segment face have
connected symmetric difference. -/
private theorem chain_segment_connected_difference
    {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hne : A ≠ B)
    (hface : IsFace (chainPolytopeHL P)
      (segment ℝ (setVector A) (setVector B))) :
    EdgeConnected ((A \ B) ∪ (B \ A)) := by
  classical
  constructor
  · by_contra hn
    apply hne
    ext p
    constructor
    · intro hpA
      by_contra hpB
      exact hn ⟨p, Or.inl ⟨hpA, hpB⟩⟩
    · intro hpB
      by_contra hpA
      exact hn ⟨p, Or.inr ⟨hpB, hpA⟩⟩
  · intro S₁ S₂ hsplit h₁ h₂ hdisj hsep
    exact chain_segment_not_face_of_split
      hA hB hsplit h₁ h₂ hdisj hsep hface

/-- Singleton chain inequalities give the coordinate bounds. -/
private theorem edge_chain_coordinate_bounds
    {z : P → ℝ} (hz : z ∈ chainPolytopeHL P) (p : P) :
    0 ≤ z p ∧ z p ≤ 1 := by
  classical
  have hz' : z ∈ chainPolytope P := by
    rw [← sec2_HL_chain_convention_proved P]
    exact hz
  have hchain : IsChainSet P ({p} : Finset P) := by
    intro x hx y hy _hne
    have hxp : x = p := by simpa using hx
    have hyp : y = p := by simpa using hy
    exact Or.inl (le_of_eq (hxp.trans hyp.symm))
  refine ⟨hz'.1 p, ?_⟩
  simpa using hz'.2 ({p} : Finset P) hchain

/-- A comparable pair of distinct elements gives a two-coordinate inequality. -/
private theorem edge_chain_pair_bound
    {z : P → ℝ} (hz : z ∈ chainPolytopeHL P)
    {a b : P} (hne : a ≠ b) (hcomp : a ≤ b ∨ b ≤ a) :
    z a + z b ≤ 1 := by
  classical
  have hz' : z ∈ chainPolytope P := by
    rw [← sec2_HL_chain_convention_proved P]
    exact hz
  have hchain : IsChainSet P ({a, b} : Finset P) := by
    intro x hx y hy _hne
    have hx' : x = a ∨ x = b := by simpa using hx
    have hy' : y = a ∨ y = b := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact Or.inl le_rfl
    · exact hcomp
    · exact hcomp.elim Or.inr Or.inl
    · exact Or.inl le_rfl
  simpa [hne] using hz'.2 ({a, b} : Finset P) hchain

private theorem edge_chainPolytopeHL_convex :
    Convex ℝ (chainPolytopeHL P) := by
  rw [sec2_HL_chain_convention_proved P]
  intro v hv w hw a b ha hb hab
  constructor
  · intro p
    change 0 ≤ a * v p + b * w p
    exact add_nonneg (mul_nonneg ha (hv.1 p))
      (mul_nonneg hb (hw.1 p))
  · intro K hK
    change Finset.sum K (fun q : P => a * v q + b * w q) ≤ 1
    calc
      Finset.sum K (fun q : P => a * v q + b * w q) =
          a * Finset.sum K (fun q : P => v q) +
            b * Finset.sum K (fun q : P => w q) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hv.2 K hK) ha)
          (mul_le_mul_of_nonneg_left (hw.2 K hK) hb)
      _ = 1 := by simpa only [mul_one] using hab

/-- For two antichains with a connected
symmetric difference some functional exposes exactly the endpoint segment. -/
private theorem chain_segment_mem_faces_of_connected
    {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B)
    (hconn : EdgeConnected ((A \ B) ∪ (B \ A))) :
    segment ℝ (setVector A) (setVector B) ∈
      faces (chainPolytopeHL P) 1 := by
  classical
  let l : (P ⊕ (P × P)) → (P → ℝ) →L[ℝ] ℝ :=
    fun i =>
      match i with
      | Sum.inl p =>
          if p ∈ A ∩ B then
            (ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ)
          else if p ∉ A ∪ B then
            -(ContinuousLinearMap.proj p : (P → ℝ) →L[ℝ] ℝ)
          else 0
      | Sum.inr pq =>
          if pq.1 ∈ A \ B ∧ pq.2 ∈ B \ A ∧
              (pq.1 ≤ pq.2 ∨ pq.2 ≤ pq.1) then
            (ContinuousLinearMap.proj pq.1 : (P → ℝ) →L[ℝ] ℝ) +
              (ContinuousLinearMap.proj pq.2 : (P → ℝ) →L[ℝ] ℝ)
          else 0
  have hAQ : setVector A ∈ chainPolytopeHL P := by
    rw [sec2_HL_chain_convention_proved P]
    exact setVector_antichain_mem hA
  have hBQ : setVector B ∈ chainPolytopeHL P := by
    rw [sec2_HL_chain_convention_proved P]
    exact setVector_antichain_mem hB
  have hle : ∀ i, ∀ z ∈ chainPolytopeHL P,
      l i z ≤ l i (setVector A) := by
    intro i z hz
    cases i with
    | inl p =>
        by_cases hpcommon : p ∈ A ∩ B
        · simp only [l, if_pos hpcommon]
          simpa [setVector, hpcommon.1] using
            (edge_chain_coordinate_bounds hz p).2
        · by_cases hpout : p ∉ A ∪ B
          · have hpA : p ∉ A := fun hp => hpout (Or.inl hp)
            simp only [l, if_neg hpcommon, if_pos hpout]
            simpa [setVector, hpA] using
              (neg_nonpos.mpr (hz.1 p))
          · simpa only [l, if_neg hpcommon, if_neg hpout,
              ContinuousLinearMap.zero_apply] using
              (le_rfl : (0 : ℝ) ≤ 0)
    | inr pq =>
        by_cases h : pq.1 ∈ A \ B ∧ pq.2 ∈ B \ A ∧
            (pq.1 ≤ pq.2 ∨ pq.2 ≤ pq.1)
        · have hne : pq.1 ≠ pq.2 := by
            intro heq
            apply h.1.2
            rw [heq]
            exact h.2.1.1
          simp only [l, if_pos h]
          simpa [setVector, h.1.1, h.2.1.2] using
            (edge_chain_pair_bound hz hne h.2.2)
        · simpa only [l, if_neg h, ContinuousLinearMap.zero_apply] using
            (le_rfl : (0 : ℝ) ≤ 0)
  have hBmax : ∀ i, l i (setVector B) = l i (setVector A) := by
    intro i
    cases i with
    | inl p =>
        by_cases hpcommon : p ∈ A ∩ B
        · simp only [l, if_pos hpcommon]
          simp [setVector, hpcommon.1, hpcommon.2]
        · by_cases hpout : p ∉ A ∪ B
          · have hpA : p ∉ A := fun hp => hpout (Or.inl hp)
            have hpB : p ∉ B := fun hp => hpout (Or.inr hp)
            simp only [l, if_neg hpcommon, if_pos hpout]
            simp [setVector, hpA, hpB]
          · simp only [l, if_neg hpcommon, if_neg hpout,
              ContinuousLinearMap.zero_apply]
    | inr pq =>
        by_cases h : pq.1 ∈ A \ B ∧ pq.2 ∈ B \ A ∧
            (pq.1 ≤ pq.2 ∨ pq.2 ≤ pq.1)
        · simp only [l, if_pos h]
          simp [setVector, h.1.1, h.1.2, h.2.1.1, h.2.1.2]
        · simpa only [l, if_neg h, ContinuousLinearMap.zero_apply] using
            (rfl : (0 : ℝ) = 0)
  have hTface :
      IsFace (chainPolytopeHL P)
        {z ∈ chainPolytopeHL P | ∀ i, l i z = l i (setVector A)} :=
    edge_face_of_finite_maximizers l (setVector A) hAQ hle
  have hT :
      {z ∈ chainPolytopeHL P | ∀ i, l i z = l i (setVector A)} =
        segment ℝ (setVector A) (setVector B) := by
    ext z
    constructor
    · intro hz
      have hzcommon : ∀ p ∈ A ∩ B, z p = 1 := by
        intro p hp
        have ht := hz.2 (Sum.inl p)
        simp only [l, if_pos hp] at ht
        simpa [setVector, hp.1] using ht
      have hzout : ∀ p ∉ A ∪ B, z p = 0 := by
        intro p hp
        have hpA : p ∉ A := fun hpA => hp (Or.inl hpA)
        have hpcommon : p ∉ A ∩ B :=
          fun hpAB => hp (Or.inl hpAB.1)
        have ht := hz.2 (Sum.inl p)
        simp only [l, if_neg hpcommon, if_pos hp] at ht
        simpa [setVector, hpA] using ht
      have hzpair : ∀ a ∈ A \ B, ∀ b ∈ B \ A,
          a ≤ b ∨ b ≤ a → z a + z b = 1 := by
        intro a ha b hb hcomp
        have h : a ∈ A \ B ∧ b ∈ B \ A ∧
            (a ≤ b ∨ b ≤ a) := ⟨ha, hb, hcomp⟩
        have ht := hz.2 (Sum.inr (a, b))
        simp only [l, if_pos h] at ht
        simpa [setVector, ha.1, hb.2] using ht
      let f : P → ℝ := fun p => if p ∈ A then z p else 1 - z p
      obtain ⟨t, ht⟩ := edgeConnected_constant hconn f (by
        intro p hp q hq hcomp
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact congrArg f
            (antichain_eq_of_comparable hA hp.1 hq.1 hcomp)
        · simp only [f, if_pos hp.1, if_neg hq.2]
          linarith [hzpair p hp q hq hcomp]
        · simp only [f, if_neg hp.2, if_pos hq.1]
          have hpq := hzpair q hq p hp (hcomp.elim Or.inr Or.inl)
          linarith
        · exact congrArg f
            (antichain_eq_of_comparable hB hp.1 hq.1 hcomp))
      have htbound : 0 ≤ t ∧ t ≤ 1 := by
        obtain ⟨d, hd⟩ := hconn.1
        have hbd := edge_chain_coordinate_bounds hz.1 d
        have htd := ht d hd
        rcases hd with hd | hd
        · simp only [f, if_pos hd.1] at htd
          constructor <;> linarith [hbd.1, hbd.2]
        · simp only [f, if_neg hd.2] at htd
          constructor <;> linarith [hbd.1, hbd.2]
      have hcomb : t • setVector A + (1 - t) • setVector B = z := by
        funext p
        change t * setVector A p + (1 - t) * setVector B p = z p
        by_cases hpA : p ∈ A
        · by_cases hpB : p ∈ B
          · rw [hzcommon p ⟨hpA, hpB⟩]
            simp [setVector, hpA, hpB] <;> ring
          · have htp : z p = t := by
              simpa only [f, if_pos hpA] using
                ht p (Or.inl ⟨hpA, hpB⟩)
            rw [htp]
            simp [setVector, hpA, hpB]
        · by_cases hpB : p ∈ B
          · have htp : 1 - z p = t := by
              simpa only [f, if_neg hpA] using
                ht p (Or.inr ⟨hpB, hpA⟩)
            have hzp : z p = 1 - t := by linarith
            rw [hzp]
            simp [setVector, hpA, hpB]
          · have hpout : p ∉ A ∪ B := by
              rintro (hp | hp)
              · exact hpA hp
              · exact hpB hp
            rw [hzout p hpout]
            simp [setVector, hpA, hpB]
      exact ⟨t, 1 - t, htbound.1, by linarith [htbound.2],
        by ring, hcomb⟩
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      have hzQ : a • setVector A + b • setVector B ∈ chainPolytopeHL P :=
        edge_chainPolytopeHL_convex hAQ hBQ ha hb hab
      refine ⟨hcomb ▸ hzQ, ?_⟩
      intro i
      calc
        l i z = a • l i (setVector A) + b • l i (setVector B) := by
          rw [← hcomb, map_add, map_smul, map_smul]
        _ = (a + b) • l i (setVector A) := by
          rw [hBmax i, add_smul]
        _ = l i (setVector A) := by rw [hab, one_smul]
  constructor
  · simpa only [hT] using hTface
  · have hne : setVector B ≠ setVector A := by
      intro heq
      have hsets : B = A := edge_setVector_injective heq
      simpa [hsets] using hconn.1
    change Module.finrank ℝ
      (vectorSpan ℝ (segment ℝ (setVector A) (setVector B))) = 1
    rw [vectorSpan_segment]
    first
    | exact finrank_span_singleton (sub_ne_zero.mpr hne)
    | exact Module.finrank_span_singleton (sub_ne_zero.mpr hne)
    | exact FiniteDimensional.finrank_span_singleton (sub_ne_zero.mpr hne)

end ChainClassification

/-- Geometric classification of the one-dimensional chain-polytope faces.
The combinatorial choice of endpoint order is supplied by
`edgeOrientation_unique_order`. -/
private theorem chainEdgeData_equiv (P : Type u) [Fintype P] [PartialOrder P] :
    Nonempty (↥(faces (chainPolytopeHL P) 1) ≃ ChainEdgeData P) := by
  classical
  let f : ChainEdgeData P → ↥(faces (chainPolytopeHL P) 1) :=
    fun d =>
      ⟨segment ℝ (setVector d.1.1) (setVector d.1.2),
        chain_segment_mem_faces_of_connected
          d.2.1 d.2.2.1 d.2.2.2.1⟩
  have hf_inj : Function.Injective f := by
    intro d e hde
    have hseg :
        segment ℝ (setVector d.1.1) (setVector d.1.2) =
          segment ℝ (setVector e.1.1) (setVector e.1.2) :=
      congrArg Subtype.val hde
    have hne : d.1.1 ≠ d.1.2 := by
      intro heq
      obtain ⟨p, hp⟩ := d.2.2.2.2.1
      exact hp.2 (heq ▸ hp.1)
    rcases edge_setVector_segment_eq_or_swap hne hseg with
      hsame | hswap
    · exact Subtype.ext (Prod.ext hsame.1 hsame.2)
    · have hreverse : EdgeOrientation d.1.2 d.1.1 := by
        rw [hswap.2, hswap.1]
        exact e.2.2.2.2
      exact False.elim
        (edgeOrientation_not_reverse d.2.2.2.1 d.2.2.2.2 hreverse)
  have hf_surj : Function.Surjective f := by
    intro F
    obtain ⟨A, B, hA, hB, hne, hseg⟩ := chain_one_face_segment F.2
    have hface : IsFace (chainPolytopeHL P)
        (segment ℝ (setVector A) (setVector B)) := by
      rw [← hseg]
      exact F.2.1
    have hconn : EdgeConnected ((A \ B) ∪ (B \ A)) :=
      chain_segment_connected_difference hA hB hne hface
    rcases edgeOrientation_exists hA hB hconn with hAB | hBA
    · refine ⟨⟨(A, B), hA, hB, hconn, hAB⟩, ?_⟩
      apply Subtype.ext
      change segment ℝ (setVector A) (setVector B) = F.1
      exact hseg.symm
    · have hconn' : EdgeConnected ((B \ A) ∪ (A \ B)) := by
        rw [Set.union_comm]
        exact hconn
      refine ⟨⟨(B, A), hB, hA, hconn', hBA⟩, ?_⟩
      apply Subtype.ext
      change segment ℝ (setVector B) (setVector A) = F.1
      exact (edge_segment_swap _ _).trans hseg.symm
  exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

/-- The combinatorial bijection obtained from maximal ideal elements and
minimal elements of the connected difference, with the singleton exception. -/
private theorem order_chain_edgeData_equiv
    (P : Type u) [Fintype P] [PartialOrder P] :
    Nonempty (OrderEdgeData P ≃ ChainEdgeData P) := by
  classical
  refine ⟨{
    toFun := fun e => ⟨edgePhi e.1, edgePhi_valid e⟩
    invFun := fun e => ⟨edgePsi e.1, edgePsi_valid e⟩
    left_inv := ?_
    right_inv := ?_
  }⟩
  · intro e
    apply Subtype.ext
    exact edgePsi_phi e
  · intro e
    apply Subtype.ext
    exact edgePhi_psi e

/-- `O(P)` and `C(P)` have the same number of edges (Hibi, Li, Sahara and Shikama, Theorem 2.1), in the definitions of Hibi and Li. -/
theorem equal_edges (P : Type u) [Fintype P] [PartialOrder P] : fNum (orderPolytopeHL P) 1 = fNum (chainPolytopeHL P) 1 := by
  classical
  obtain ⟨eO⟩ := orderEdgeData_equiv P
  obtain ⟨eC⟩ := chainEdgeData_equiv P
  obtain ⟨eOC⟩ := order_chain_edgeData_equiv P
  have e :
      ↥(faces (orderPolytopeHL P) 1) ≃
        ↥(faces (chainPolytopeHL P) 1) :=
    (eO.trans eOC).trans eC.symm
  unfold fNum
  exact Set.ncard_congr' e

end HibiLi.Proofs
