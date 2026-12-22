/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HibiLi.Defs.Switch

@[expose] public section

/-! # A poset without `X` has unimodularly equivalent order and chain polytopes

The explicit map of Hibi and Li (arXiv:1208.4029v1, proof of Theorem 2.1). -/

namespace HibiLi

open Finset

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]

/-- `x` lies in the lower part of `P`: the elements below `x` form a chain. -/
private def ocLowerChain (x : P) : Prop :=
  ∀ a b : P, a < x → b < x → a ≤ b ∨ b ≤ a

private theorem ocLowerChain_of_le {x y : P}
    (hy : ocLowerChain y) (hxy : x ≤ y) : ocLowerChain x := by
  intro a b ha hb
  exact hy a b (lt_of_lt_of_le ha hxy) (lt_of_lt_of_le hb hxy)

private theorem oc_not_lowerChain_of_le {x y : P}
    (hx : ¬ ocLowerChain x) (hxy : x ≤ y) : ¬ ocLowerChain y := by
  intro hy
  exact hx (ocLowerChain_of_le hy hxy)

private theorem ocUpperChain_of_not_lowerChain
    (hX : ¬ ContainsX P) {x : P} (hx : ¬ ocLowerChain x) :
    ∀ a b : P, x < a → x < b → a ≤ b ∨ b ≤ a := by
  classical
  intro a b ha hb
  by_contra hab
  apply hx
  intro c d hc hd
  by_contra hcd
  apply hX
  exact ⟨c, d, x, a, b, hc, hd, ha, hb,
    (fun h => hcd (Or.inl h)),
    (fun h => hcd (Or.inr h)),
    (fun h => hab (Or.inl h)),
    (fun h => hab (Or.inr h))⟩

private theorem ocLower_comparable {x a b : P}
    (hx : ocLowerChain x) (ha : a ≤ x) (hb : b ≤ x) :
    a ≤ b ∨ b ≤ a := by
  rcases lt_or_eq_of_le ha with ha | ha
  · rcases lt_or_eq_of_le hb with hb | hb
    · exact hx a b ha hb
    · subst b
      exact Or.inl (le_of_lt ha)
  · subst a
    exact Or.inr hb

private theorem ocUpper_comparable
    (hX : ¬ ContainsX P) {x a b : P}
    (hx : ¬ ocLowerChain x) (ha : x ≤ a) (hb : x ≤ b) :
    a ≤ b ∨ b ≤ a := by
  rcases lt_or_eq_of_le ha with ha | ha
  · rcases lt_or_eq_of_le hb with hb | hb
    · exact ocUpperChain_of_not_lowerChain hX hx a b ha hb
    · subst b
      exact Or.inr (le_of_lt ha)
  · subst a
    exact Or.inl hb

private noncomputable def ocDown (x : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun y => y ≤ x)

private noncomputable def ocUp (x : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun y => x ≤ y)

private theorem oc_mem_down {x y : P} :
    y ∈ ocDown x ↔ y ≤ x := by
  classical
  simp [ocDown]

private theorem oc_mem_up {x y : P} :
    y ∈ ocUp x ↔ x ≤ y := by
  classical
  simp [ocUp]

private theorem ocDown_subset {p q : P} (hpq : p ≤ q) :
    ocDown p ⊆ ocDown q := by
  intro y hy
  exact oc_mem_down.mpr ((oc_mem_down.mp hy).trans hpq)

private theorem ocUp_subset {p q : P} (hpq : p ≤ q) :
    ocUp q ⊆ ocUp p := by
  intro y hy
  exact oc_mem_up.mpr (hpq.trans (oc_mem_up.mp hy))

private theorem ocDown_isChain {x : P} (hx : ocLowerChain x) :
    IsChainSet P (ocDown x) := by
  intro a ha b hb _
  exact ocLower_comparable hx (oc_mem_down.mp ha) (oc_mem_down.mp hb)

private theorem ocUp_isChain
    (hX : ¬ ContainsX P) {x : P} (hx : ¬ ocLowerChain x) :
    IsChainSet P (ocUp x) := by
  intro a ha b hb _
  exact ocUpper_comparable hX hx (oc_mem_up.mp ha) (oc_mem_up.mp hb)

private theorem ocDown_disjoint_ocUp {p q : P}
    (hp : ocLowerChain p) (hq : ¬ ocLowerChain q) :
    Disjoint (ocDown p) (ocUp q) := by
  apply Finset.disjoint_left.mpr
  intro y hyd hyu
  apply hq
  exact ocLowerChain_of_le hp
    ((oc_mem_up.mp hyu).trans (oc_mem_down.mp hyd))

private theorem ocDown_union_ocUp_isChain
    (hX : ¬ ContainsX P) {p q : P}
    (hp : ocLowerChain p) (hq : ¬ ocLowerChain q) (hpq : p ≤ q) :
    IsChainSet P (ocDown p ∪ ocUp q) := by
  intro a ha b hb _
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp hb with hb | hb
    · exact ocLower_comparable hp
        (oc_mem_down.mp ha) (oc_mem_down.mp hb)
    · exact Or.inl
        ((oc_mem_down.mp ha).trans (hpq.trans (oc_mem_up.mp hb)))
  · rcases Finset.mem_union.mp hb with hb | hb
    · exact Or.inr
        ((oc_mem_down.mp hb).trans (hpq.trans (oc_mem_up.mp ha)))
    · exact ocUpper_comparable hX hq
        (oc_mem_up.mp ha) (oc_mem_up.mp hb)

/-- Nonnegativity makes maximal-chain inequalities equivalent to all-chain
inequalities in a finite poset. -/
private theorem oc_mem_chainPolytope_iff_mem_chainPolytopeHL (b : P → ℝ) :
    b ∈ chainPolytope P ↔ b ∈ chainPolytopeHL P := by
  classical
  constructor
  · rintro ⟨hb0, hbchain⟩
    refine ⟨hb0, ?_⟩
    intro K hK
    exact hbchain K hK.isChain
  · rintro ⟨hb0, hbchain⟩
    refine ⟨hb0, ?_⟩
    intro K hK
    have hc : IsChain (· ≤ ·) (K : Set P) := hK
    obtain ⟨M, hM, hKM⟩ := hc.exists_maxChain
    have hM' : IsMaxChain (· ≤ ·) (M.toFinset : Set P) := by
      simpa only [Set.coe_toFinset] using hM
    calc
      (∑ y ∈ K, b y) ≤ ∑ y ∈ M.toFinset, b y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          exact Set.mem_toFinset.mpr (hKM hy)
        · intro y _ _
          exact hb0 y
      _ ≤ 1 := hbchain M.toFinset hM'

private theorem oc_chainPolytopeHL_eq :
    chainPolytopeHL P = chainPolytope P := by
  ext b
  exact (oc_mem_chainPolytope_iff_mem_chainPolytopeHL b).symm

/-- Sums over finite principal sections determine all coordinates on a subset
closed under taking those sections. -/
private theorem oc_sectionSums_eq {R : Type*} [AddCommGroup R]
    (S : P → Finset P) (C : P → Prop)
    (hself : ∀ x, x ∈ S x)
    (hsub : ∀ x y, y ∈ S x → S y ⊆ S x)
    (hanti : ∀ x y, y ∈ S x → x ∈ S y → x = y)
    (hC : ∀ x y, C x → y ∈ S x → C y)
    {b c : P → R}
    (hs : ∀ x, C x → (∑ y ∈ S x, b y) = ∑ y ∈ S x, c y) :
    ∀ x, C x → b x = c x := by
  classical
  have haux (n : ℕ) :
      ∀ x : P, (S x).card = n → C x → b x = c x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hn hx
      have he :
          (∑ y ∈ (S x).erase x, b y) =
            ∑ y ∈ (S x).erase x, c y := by
        apply Finset.sum_congr rfl
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyne, hy⟩
        have hsy : S y ⊆ (S x).erase x := by
          intro z hz
          refine Finset.mem_erase.mpr ⟨?_, hsub x y hy hz⟩
          intro hzx
          subst z
          have hxy : x = y := hanti x y hy hz
          subst y
          exact hyne rfl
        have hlt : (S y).card < n := by
          have hcard := Finset.card_le_card hsy
          have hpos : 0 < (S x).card :=
            Finset.card_pos.mpr ⟨x, hself x⟩
          have herase :
              ((S x).erase x).card = (S x).card - 1 :=
            Finset.card_erase_of_mem (hself x)
          omega
        exact ih (S y).card hlt y rfl (hC x y hx hy)
      have hh :
          (∑ y ∈ (S x).erase x, c y) + b x =
            (∑ y ∈ (S x).erase x, c y) + c x := by
        calc
          (∑ y ∈ (S x).erase x, c y) + b x =
              (∑ y ∈ (S x).erase x, b y) + b x := by rw [he]
          _ = ∑ y ∈ S x, b y :=
            Finset.sum_erase_add _ _ (hself x)
          _ = ∑ y ∈ S x, c y := hs x hx
          _ = (∑ y ∈ (S x).erase x, c y) + c x :=
            (Finset.sum_erase_add _ _ (hself x)).symm
      exact add_left_cancel hh
  intro x hx
  exact haux (S x).card x rfl hx

/-- The inverse map, written with the sums over the elements above and below `x`. -/
private noncomputable def ocReconstruct (b : P → ℝ) (x : P) : ℝ := by
  classical
  exact if ocLowerChain x then
    1 - ∑ y ∈ ocDown x, b y
  else
    ∑ y ∈ ocUp x, b y

/-- Integral coefficients of the reconstruction map, in row-vector convention. -/
private noncomputable def ocInverseMatrix : Matrix P P ℤ := by
  classical
  exact fun i j =>
    if ocLowerChain j then
      if i ≤ j then -1 else 0
    else
      if j ≤ i then 1 else 0

private noncomputable def ocInverseShift : P → ℤ := by
  classical
  exact fun j => if ocLowerChain j then 1 else 0

private theorem ocReconstruct_eq_affine (b : P → ℝ) :
    ocReconstruct b =
      Matrix.vecMul b
          ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ)) +
        (fun i => (ocInverseShift i : ℝ)) := by
  classical
  funext x
  change ocReconstruct b x =
    (∑ i : P, b i * ((ocInverseMatrix (P := P) i x : ℤ) : ℝ)) +
      (ocInverseShift x : ℝ)
  by_cases hx : ocLowerChain x
  · have hsum :
        (∑ i : P, b i * ((ocInverseMatrix (P := P) i x : ℤ) : ℝ)) =
          -(∑ i ∈ ocDown x, b i) := by
      calc
        (∑ i : P, b i * ((ocInverseMatrix (P := P) i x : ℤ) : ℝ)) =
            ∑ i : P, -(if i ≤ x then b i else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hix : i ≤ x <;>
                simp [ocInverseMatrix, hx, hix]
        _ = -(∑ i ∈ ocDown x, b i) := by
          simp only [Finset.sum_neg_distrib, ocDown, Finset.sum_filter]
    rw [hsum]
    simp only [ocReconstruct, ocInverseShift, if_pos hx, Int.cast_one]
    ring
  · have hsum :
        (∑ i : P, b i * ((ocInverseMatrix (P := P) i x : ℤ) : ℝ)) =
          ∑ i ∈ ocUp x, b i := by
      simp only [ocUp, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hxi : x ≤ i <;>
        simp [ocInverseMatrix, hx, hxi]
    rw [hsum]
    simp [ocReconstruct, ocInverseShift, hx]

/-- Reconstruction is injective even without the forbidden-subposet hypothesis. -/
private theorem ocReconstruct_injective :
    Function.Injective (ocReconstruct (P := P)) := by
  classical
  intro b c hbc
  have hd : ∀ x, ocLowerChain x → b x = c x := by
    refine oc_sectionSums_eq ocDown ocLowerChain
      (fun x => oc_mem_down.mpr le_rfl) ?_ ?_ ?_ ?_
    · intro x y hy
      exact ocDown_subset (oc_mem_down.mp hy)
    · intro x y hy hx
      exact le_antisymm (oc_mem_down.mp hx) (oc_mem_down.mp hy)
    · intro x y hx hy
      exact ocLowerChain_of_le hx (oc_mem_down.mp hy)
    · intro x hx
      have hh := congrFun hbc x
      simp only [ocReconstruct, if_pos hx] at hh
      linarith
  have hu : ∀ x, ¬ ocLowerChain x → b x = c x := by
    refine oc_sectionSums_eq ocUp (fun x => ¬ ocLowerChain x)
      (fun x => oc_mem_up.mpr le_rfl) ?_ ?_ ?_ ?_
    · intro x y hy
      exact ocUp_subset (oc_mem_up.mp hy)
    · intro x y hy hx
      exact le_antisymm (oc_mem_up.mp hy) (oc_mem_up.mp hx)
    · intro x y hx hy
      exact oc_not_lowerChain_of_le hx (oc_mem_up.mp hy)
    · intro x hx
      simpa only [ocReconstruct, if_neg hx] using congrFun hbc x
  funext x
  by_cases hx : ocLowerChain x
  · exact hd x hx
  · exact hu x hx

private theorem ocInverseMatrix_vecMul_injective :
    Function.Injective (fun b : P → ℝ =>
      Matrix.vecMul b
        ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ))) := by
  intro b c hbc
  dsimp only at hbc
  apply ocReconstruct_injective
  rw [ocReconstruct_eq_affine b, ocReconstruct_eq_affine c, hbc]

/-- Reconstruction sends the all-chain version of the chain polytope into
Hibi–Li's order polytope. -/
private theorem ocReconstruct_mem_orderPolytope
    (hX : ¬ ContainsX P) {b : P → ℝ} (hb : b ∈ chainPolytope P) :
    ocReconstruct b ∈ orderPolytopeHL P := by
  classical
  rcases hb with ⟨hb0, hbchain⟩
  have hdown (x : P) (hx : ocLowerChain x) :
      0 ≤ (∑ y ∈ ocDown x, b y) ∧
        (∑ y ∈ ocDown x, b y) ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg (fun y _ => hb0 y)
    · exact hbchain (ocDown x) (ocDown_isChain hx)
  have hup (x : P) (hx : ¬ ocLowerChain x) :
      0 ≤ (∑ y ∈ ocUp x, b y) ∧
        (∑ y ∈ ocUp x, b y) ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg (fun y _ => hb0 y)
    · exact hbchain (ocUp x) (ocUp_isChain hX hx)
  change
    (∀ x, 0 ≤ ocReconstruct b x ∧ ocReconstruct b x ≤ 1) ∧
      ∀ p q, p ≤ q → ocReconstruct b q ≤ ocReconstruct b p
  constructor
  · intro x
    by_cases hx : ocLowerChain x
    · rcases hdown x hx with ⟨h0, h1⟩
      simp only [ocReconstruct, if_pos hx]
      constructor <;> linarith
    · rcases hup x hx with ⟨h0, h1⟩
      simp only [ocReconstruct, if_neg hx]
      exact ⟨h0, h1⟩
  · intro p q hpq
    by_cases hp : ocLowerChain p
    · by_cases hq : ocLowerChain q
      · have hs :
            (∑ y ∈ ocDown p, b y) ≤
              ∑ y ∈ ocDown q, b y := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact ocDown_subset hpq
          · intro y _ _
            exact hb0 y
        simp only [ocReconstruct, if_pos hp, if_pos hq]
        linarith
      · have hdis : Disjoint (ocDown p) (ocUp q) :=
          ocDown_disjoint_ocUp hp hq
        have hs := hbchain (ocDown p ∪ ocUp q)
          (ocDown_union_ocUp_isChain hX hp hq hpq)
        rw [Finset.sum_union hdis] at hs
        simp only [ocReconstruct, if_pos hp, if_neg hq]
        linarith
    · have hq : ¬ ocLowerChain q :=
        oc_not_lowerChain_of_le hp hpq
      have hs :
          (∑ y ∈ ocUp q, b y) ≤
            ∑ y ∈ ocUp p, b y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact ocUp_subset hpq
        · intro y _ _
          exact hb0 y
      simp only [ocReconstruct, if_neg hp, if_neg hq]
      exact hs

private theorem ocReconstruct_mem_orderPolytope_of_mem_chainPolytopeHL
    (hX : ¬ ContainsX P) {b : P → ℝ} (hb : b ∈ chainPolytopeHL P) :
    ocReconstruct b ∈ orderPolytopeHL P := by
  apply ocReconstruct_mem_orderPolytope hX
  exact (oc_mem_chainPolytope_iff_mem_chainPolytopeHL b).mpr hb

/-- A nonempty finite totally ordered subset has a greatest element. -/
private theorem oc_finset_greatest
    (S : Finset P)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a)
    (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ y ∈ S, y ≤ p := by
  classical
  revert hS hne
  induction S using Finset.induction_on with
  | empty =>
      intro hS hne
      rcases hne with ⟨p, hp⟩
      simp at hp
  | @insert a S ha ih =>
      intro hS hne
      by_cases hs : S.Nonempty
      · obtain ⟨p, hp, hmax⟩ := ih
          (fun u hu v hv =>
            hS u (Finset.mem_insert_of_mem hu)
              v (Finset.mem_insert_of_mem hv)) hs
        rcases hS a (Finset.mem_insert_self a S)
            p (Finset.mem_insert_of_mem hp) with hap | hpa
        · refine ⟨p, Finset.mem_insert_of_mem hp, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hap
          · exact hmax y hy
        · refine ⟨a, Finset.mem_insert_self a S, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · exact (hmax y hy).trans hpa
      · refine ⟨a, Finset.mem_insert_self a S, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · exact (hs ⟨y, hy⟩).elim

private theorem oc_finset_least
    (S : Finset P)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a)
    (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ y ∈ S, p ≤ y := by
  exact oc_finset_greatest (P := Pᵒᵈ) S
    (fun a ha b hb => (hS a ha b hb).symm) hne

/-- Maximality forces a point comparable with the entire chain into the chain. -/
private theorem oc_mem_maxChain_of_comparable
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P))
    {y : P} (hy : ∀ z ∈ K, y ≤ z ∨ z ≤ y) :
    y ∈ K := by
  have hins : IsChain (· ≤ ·) (insert y (K : Set P)) := by
    intro a ha b hb hab
    by_cases hay : a = y
    · subst a
      rcases Set.mem_insert_iff.mp hb with hby | hbK
      · subst b
        exact Or.inl le_rfl
      · exact hy b hbK
    · have haK : a ∈ K :=
        (Set.mem_insert_iff.mp ha).resolve_left hay
      by_cases hby : b = y
      · subst b
        exact (hy a haK).symm
      · have hbK : b ∈ K :=
          (Set.mem_insert_iff.mp hb).resolve_left hby
        exact hK.isChain haK hbK hab
  have heq : (K : Set P) = insert y (K : Set P) :=
    hK.2 hins (Set.subset_insert y (K : Set P))
  exact heq.symm.subset (by simp)

private theorem ocDown_subset_maxChain
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P))
    {p : P} (hp : p ∈ K) (hpA : ocLowerChain p) :
    ocDown p ⊆ K := by
  intro y hy
  apply oc_mem_maxChain_of_comparable hK
  intro z hz
  rcases hK.isChain.total hp hz with hpz | hzp
  · exact Or.inl ((oc_mem_down.mp hy).trans hpz)
  · exact ocLower_comparable hpA (oc_mem_down.mp hy) hzp

private theorem ocUp_subset_maxChain
    (hX : ¬ ContainsX P)
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P))
    {q : P} (hq : q ∈ K) (hqB : ¬ ocLowerChain q) :
    ocUp q ⊆ K := by
  intro y hy
  apply oc_mem_maxChain_of_comparable hK
  intro z hz
  rcases hK.isChain.total hq hz with hqz | hzq
  · exact ocUpper_comparable hX hqB (oc_mem_up.mp hy) hqz
  · exact Or.inr (hzq.trans (oc_mem_up.mp hy))

private noncomputable def ocPartA (K : Finset P) : Finset P := by
  classical
  exact K.filter (fun x => ocLowerChain x)

private noncomputable def ocPartB (K : Finset P) : Finset P := by
  classical
  exact K.filter (fun x => ¬ ocLowerChain x)

private theorem oc_mem_partA {K : Finset P} {y : P} :
    y ∈ ocPartA K ↔ y ∈ K ∧ ocLowerChain y := by
  classical
  simp [ocPartA]

private theorem oc_mem_partB {K : Finset P} {y : P} :
    y ∈ ocPartB K ↔ y ∈ K ∧ ¬ ocLowerChain y := by
  classical
  simp [ocPartB]

/-- The lower part of a maximal chain, if nonempty, is a principal down-section. -/
private theorem oc_partA_eq_down
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P))
    (hne : (ocPartA K).Nonempty) :
    ∃ p ∈ K, ocLowerChain p ∧ ocPartA K = ocDown p := by
  obtain ⟨p, hp, hmax⟩ := oc_finset_greatest (ocPartA K)
    (fun a ha b hb =>
      hK.isChain.total (oc_mem_partA.mp ha).1 (oc_mem_partA.mp hb).1) hne
  rcases oc_mem_partA.mp hp with ⟨hpK, hpA⟩
  refine ⟨p, hpK, hpA, ?_⟩
  ext y
  constructor
  · intro hy
    exact oc_mem_down.mpr (hmax y hy)
  · intro hy
    exact oc_mem_partA.mpr
      ⟨ocDown_subset_maxChain hK hpK hpA hy,
        ocLowerChain_of_le hpA (oc_mem_down.mp hy)⟩

/-- The upper part of a maximal chain, if nonempty, is a principal up-section. -/
private theorem oc_partB_eq_up
    (hX : ¬ ContainsX P)
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P))
    (hne : (ocPartB K).Nonempty) :
    ∃ q ∈ K, ¬ ocLowerChain q ∧ ocPartB K = ocUp q := by
  obtain ⟨q, hq, hmin⟩ := oc_finset_least (ocPartB K)
    (fun a ha b hb =>
      hK.isChain.total (oc_mem_partB.mp ha).1 (oc_mem_partB.mp hb).1) hne
  rcases oc_mem_partB.mp hq with ⟨hqK, hqB⟩
  refine ⟨q, hqK, hqB, ?_⟩
  ext y
  constructor
  · intro hy
    exact oc_mem_up.mpr (hmin y hy)
  · intro hy
    exact oc_mem_partB.mpr
      ⟨ocUp_subset_maxChain hX hK hqK hqB hy,
        oc_not_lowerChain_of_le hqB (oc_mem_up.mp hy)⟩

/-- The order inequalities of a reconstructed vector imply every maximal-chain
sum inequality, without assuming nonnegativity of the original vector. -/
private theorem oc_maxChain_sum_le_of_reconstruct
    (hX : ¬ ContainsX P) {b : P → ℝ}
    (hv : ocReconstruct b ∈ orderPolytopeHL P)
    {K : Finset P} (hK : IsMaxChain (· ≤ ·) (K : Set P)) :
    (∑ y ∈ K, b y) ≤ 1 := by
  classical
  have hdis : Disjoint (ocPartA K) (ocPartB K) := by
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    exact (oc_mem_partB.mp hyB).2 (oc_mem_partA.mp hyA).2
  have hunion : ocPartA K ∪ ocPartB K = K := by
    ext y
    simp only [Finset.mem_union, oc_mem_partA, oc_mem_partB]
    tauto
  have hsum :
      (∑ y ∈ K, b y) =
        (∑ y ∈ ocPartA K, b y) + ∑ y ∈ ocPartB K, b y := by
    calc
      (∑ y ∈ K, b y) =
          ∑ y ∈ ocPartA K ∪ ocPartB K, b y := by rw [hunion]
      _ = (∑ y ∈ ocPartA K, b y) + ∑ y ∈ ocPartB K, b y :=
        Finset.sum_union hdis
  by_cases hA : (ocPartA K).Nonempty
  · obtain ⟨p, hpK, hpA, heqA⟩ := oc_partA_eq_down hK hA
    have hsumA :
        (∑ y ∈ ocPartA K, b y) = 1 - ocReconstruct b p := by
      rw [heqA]
      simp only [ocReconstruct, if_pos hpA]
      ring
    by_cases hB : (ocPartB K).Nonempty
    · obtain ⟨q, hqK, hqB, heqB⟩ := oc_partB_eq_up hX hK hB
      have hsumB :
          (∑ y ∈ ocPartB K, b y) = ocReconstruct b q := by
        rw [heqB]
        simp only [ocReconstruct, if_neg hqB]
      have hpq : p ≤ q := by
        rcases hK.isChain.total hpK hqK with hpq | hqp
        · exact hpq
        · exact (hqB (ocLowerChain_of_le hpA hqp)).elim
      have hmono := hv.2 p q hpq
      linarith
    · have hzeroB : (∑ y ∈ ocPartB K, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp
      have hp0 := (hv.1 p).1
      linarith
  · have hzeroA : (∑ y ∈ ocPartA K, b y) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp
    by_cases hB : (ocPartB K).Nonempty
    · obtain ⟨q, hqK, hqB, heqB⟩ := oc_partB_eq_up hX hK hB
      have hsumB :
          (∑ y ∈ ocPartB K, b y) = ocReconstruct b q := by
        rw [heqB]
        simp only [ocReconstruct, if_neg hqB]
      have hq1 := (hv.1 q).2
      linarith
    · have hzeroB : (∑ y ∈ ocPartB K, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp
      linarith

private theorem ocReconstruct_mem_orderPolytope_iff_of_nonneg
    (hX : ¬ ContainsX P) {b : P → ℝ} (hb0 : ∀ x, 0 ≤ b x) :
    ocReconstruct b ∈ orderPolytopeHL P ↔ b ∈ chainPolytopeHL P := by
  constructor
  · intro hv
    refine ⟨hb0, ?_⟩
    intro K hK
    exact oc_maxChain_sum_le_of_reconstruct hX hv hK
  · intro hb
    exact ocReconstruct_mem_orderPolytope_of_mem_chainPolytopeHL hX hb

/-- A nonempty strict down-section in the lower part is itself principal. -/
private theorem oc_down_erase_eq_down
    {x : P} (hx : ocLowerChain x)
    (hne : ((ocDown x).erase x).Nonempty) :
    ∃ p : P, p < x ∧ ocLowerChain p ∧
      ocDown p = (ocDown x).erase x := by
  classical
  obtain ⟨p, hp, hmax⟩ := oc_finset_greatest ((ocDown x).erase x)
    (fun a ha b hb =>
      ocLower_comparable hx
        (oc_mem_down.mp (Finset.mem_erase.mp ha).2)
        (oc_mem_down.mp (Finset.mem_erase.mp hb).2)) hne
  have hpx : p ≤ x := oc_mem_down.mp (Finset.mem_erase.mp hp).2
  have hplt : p < x :=
    lt_of_le_of_ne hpx (Finset.mem_erase.mp hp).1
  refine ⟨p, hplt, ocLowerChain_of_le hx hpx, ?_⟩
  ext y
  constructor
  · intro hy
    have hyp : y ≤ p := oc_mem_down.mp hy
    exact Finset.mem_erase.mpr
      ⟨ne_of_lt (lt_of_le_of_lt hyp hplt),
        oc_mem_down.mpr (hyp.trans hpx)⟩
  · intro hy
    exact oc_mem_down.mpr (hmax y hy)

/-- A nonempty strict up-section in the upper part is itself principal. -/
private theorem oc_up_erase_eq_up
    (hX : ¬ ContainsX P) {x : P} (hx : ¬ ocLowerChain x)
    (hne : ((ocUp x).erase x).Nonempty) :
    ∃ q : P, x < q ∧ ¬ ocLowerChain q ∧
      ocUp q = (ocUp x).erase x := by
  classical
  obtain ⟨q, hq, hmin⟩ := oc_finset_least ((ocUp x).erase x)
    (fun a ha b hb =>
      ocUpper_comparable hX hx
        (oc_mem_up.mp (Finset.mem_erase.mp ha).2)
        (oc_mem_up.mp (Finset.mem_erase.mp hb).2)) hne
  have hxq : x ≤ q := oc_mem_up.mp (Finset.mem_erase.mp hq).2
  have hxlt : x < q :=
    lt_of_le_of_ne hxq (Ne.symm (Finset.mem_erase.mp hq).1)
  refine ⟨q, hxlt, oc_not_lowerChain_of_le hx hxq, ?_⟩
  ext y
  constructor
  · intro hy
    have hqy : q ≤ y := oc_mem_up.mp hy
    exact Finset.mem_erase.mpr
      ⟨ne_of_gt (lt_of_lt_of_le hxlt hqy),
        oc_mem_up.mpr (hxq.trans hqy)⟩
  · intro hy
    exact oc_mem_up.mpr (hmin y hy)

/-- Order-polytope membership of a reconstruction already forces all original
coordinates to be nonnegative. -/
private theorem oc_nonneg_of_reconstruct_mem_orderPolytope
    (hX : ¬ ContainsX P) {b : P → ℝ}
    (hv : ocReconstruct b ∈ orderPolytopeHL P) :
    ∀ x, 0 ≤ b x := by
  classical
  intro x
  by_cases hx : ocLowerChain x
  · have hs :
        (∑ y ∈ (ocDown x).erase x, b y) + b x =
          ∑ y ∈ ocDown x, b y :=
      Finset.sum_erase_add _ _ (oc_mem_down.mpr le_rfl)
    by_cases hne : ((ocDown x).erase x).Nonempty
    · obtain ⟨p, hpx, hpA, heq⟩ := oc_down_erase_eq_down hx hne
      have hmono := hv.2 p x hpx.le
      simp only [ocReconstruct, if_pos hx, if_pos hpA, heq] at hmono
      linarith
    · have hz : (∑ y ∈ (ocDown x).erase x, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
      have hbound := (hv.1 x).2
      simp only [ocReconstruct, if_pos hx] at hbound
      linarith
  · have hs :
        (∑ y ∈ (ocUp x).erase x, b y) + b x =
          ∑ y ∈ ocUp x, b y :=
      Finset.sum_erase_add _ _ (oc_mem_up.mpr le_rfl)
    by_cases hne : ((ocUp x).erase x).Nonempty
    · obtain ⟨q, hxq, hqB, heq⟩ := oc_up_erase_eq_up hX hx hne
      have hmono := hv.2 x q hxq.le
      simp only [ocReconstruct, if_neg hx, if_neg hqB, heq] at hmono
      linarith
    · have hz : (∑ y ∈ (ocUp x).erase x, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
      have hbound := (hv.1 x).1
      simp only [ocReconstruct, if_neg hx] at hbound
      linarith

private theorem ocReconstruct_mem_orderPolytope_iff
    (hX : ¬ ContainsX P) {b : P → ℝ} :
    ocReconstruct b ∈ orderPolytopeHL P ↔ b ∈ chainPolytopeHL P := by
  constructor
  · intro hv
    exact (ocReconstruct_mem_orderPolytope_iff_of_nonneg hX
      (oc_nonneg_of_reconstruct_mem_orderPolytope hX hv)).mp hv
  · exact ocReconstruct_mem_orderPolytope_of_mem_chainPolytopeHL hX

/-- The real reconstruction map is surjective by finite-dimensional linear
algebra, using the injectivity already proved by section sums. -/
private theorem ocReconstruct_surjective :
    Function.Surjective (ocReconstruct (P := P)) := by
  have hunit :
      IsUnit ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ)) :=
    Matrix.vecMul_injective_iff_isUnit.mp ocInverseMatrix_vecMul_injective
  have hsurj :
      Function.Surjective (fun b : P → ℝ =>
        Matrix.vecMul b
          ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ))) :=
    Matrix.vecMul_surjective_iff_isUnit.mpr hunit
  intro v
  obtain ⟨b, hb⟩ := hsurj (v - (fun i => (ocInverseShift i : ℝ)))
  dsimp only at hb
  refine ⟨b, ?_⟩
  rw [ocReconstruct_eq_affine b, hb]
  exact sub_add_cancel _ _

private theorem ocReconstruct_image
    (hX : ¬ ContainsX P) :
    ocReconstruct '' chainPolytopeHL P = orderPolytopeHL P := by
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ocReconstruct_mem_orderPolytope_of_mem_chainPolytopeHL hX hb
  · intro hv
    obtain ⟨b, hb⟩ := ocReconstruct_surjective (P := P) v
    refine ⟨b, ?_, hb⟩
    apply (ocReconstruct_mem_orderPolytope_iff hX).mp
    rw [hb]
    exact hv

/-- Integral reconstructed coordinates force integral original coordinates.
This will let real surjectivity yield surjectivity over the integer lattice. -/
private theorem oc_integral_of_reconstruct_integral
    (hX : ¬ ContainsX P) {b : P → ℝ}
    (hv : ∀ x, ∃ z : ℤ, (z : ℝ) = ocReconstruct b x) :
    ∀ x, ∃ z : ℤ, (z : ℝ) = b x := by
  classical
  intro x
  obtain ⟨zx, hzx⟩ := hv x
  by_cases hx : ocLowerChain x
  · have hs :
        (∑ y ∈ (ocDown x).erase x, b y) + b x =
          ∑ y ∈ ocDown x, b y :=
      Finset.sum_erase_add _ _ (oc_mem_down.mpr le_rfl)
    have hxrec :
        ocReconstruct b x = 1 - ∑ y ∈ ocDown x, b y := by
      simp only [ocReconstruct, if_pos hx]
    by_cases hne : ((ocDown x).erase x).Nonempty
    · obtain ⟨p, hpx, hpA, heq⟩ := oc_down_erase_eq_down hx hne
      obtain ⟨zp, hzp⟩ := hv p
      have hprec :
          ocReconstruct b p =
            1 - ∑ y ∈ (ocDown x).erase x, b y := by
        simp only [ocReconstruct, if_pos hpA, heq]
      refine ⟨zp - zx, ?_⟩
      push_cast
      linarith
    · have hz : (∑ y ∈ (ocDown x).erase x, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
      refine ⟨1 - zx, ?_⟩
      push_cast
      linarith
  · have hs :
        (∑ y ∈ (ocUp x).erase x, b y) + b x =
          ∑ y ∈ ocUp x, b y :=
      Finset.sum_erase_add _ _ (oc_mem_up.mpr le_rfl)
    have hxrec :
        ocReconstruct b x = ∑ y ∈ ocUp x, b y := by
      simp only [ocReconstruct, if_neg hx]
    by_cases hne : ((ocUp x).erase x).Nonempty
    · obtain ⟨q, hxq, hqB, heq⟩ := oc_up_erase_eq_up hX hx hne
      obtain ⟨zq, hzq⟩ := hv q
      have hqrec :
          ocReconstruct b q =
            ∑ y ∈ (ocUp x).erase x, b y := by
        simp only [ocReconstruct, if_neg hqB, heq]
      refine ⟨zx - zq, ?_⟩
      push_cast
      linarith
    · have hz : (∑ y ∈ (ocUp x).erase x, b y) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
      refine ⟨zx, ?_⟩
      linarith

/-- Casting commutes with row-vector multiplication. -/
private theorem oc_cast_vecMul (b : P → ℤ) (A : Matrix P P ℤ) :
    (fun i => ((Matrix.vecMul b A i : ℤ) : ℝ)) =
      Matrix.vecMul (fun i => (b i : ℝ))
        (A.map (Int.cast : ℤ → ℝ)) := by
  funext i
  change ((∑ j : P, b j * A j i : ℤ) : ℝ) =
    ∑ j : P, (b j : ℝ) * (A j i : ℝ)
  simp

/-- Casting commutes with matrix multiplication. -/
private theorem oc_cast_matrix_mul (A B : Matrix P P ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  change ((∑ k : P, A i k * B k j : ℤ) : ℝ) =
    ∑ k : P, (A i k : ℝ) * (B k j : ℝ)
  simp

/-- Real surjectivity and integrality recovery give integer surjectivity of
the linear part of reconstruction. -/
private theorem ocInverseMatrix_vecMul_surjective_int
    (hX : ¬ ContainsX P) :
    Function.Surjective (fun b : P → ℤ =>
      Matrix.vecMul b (ocInverseMatrix (P := P))) := by
  classical
  intro z
  obtain ⟨b, hb⟩ := ocReconstruct_surjective (P := P)
    (fun i => ((z i + ocInverseShift i : ℤ) : ℝ))
  have hrec : ∀ i, ∃ m : ℤ, (m : ℝ) = ocReconstruct b i := by
    intro i
    exact ⟨z i + ocInverseShift i, (congrFun hb i).symm⟩
  have hint : ∀ i, ∃ m : ℤ, (m : ℝ) = b i :=
    oc_integral_of_reconstruct_integral hX hrec
  choose c hc using hint
  have hc' : (fun i => (c i : ℝ)) = b := funext hc
  have hlinear :
      Matrix.vecMul b
          ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ)) =
        (fun i => (z i : ℝ)) := by
    have hb' := hb
    rw [ocReconstruct_eq_affine b] at hb'
    funext i
    have hi := congrFun hb' i
    change
      Matrix.vecMul b
          ((ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ)) i +
        (ocInverseShift i : ℝ) =
          ((z i + ocInverseShift i : ℤ) : ℝ) at hi
    simp only [Int.cast_add] at hi
    linarith
  refine ⟨c, ?_⟩
  have hcast :
      (fun i =>
        ((Matrix.vecMul c (ocInverseMatrix (P := P)) i : ℤ) : ℝ)) =
          (fun i => (z i : ℝ)) := by
    rw [oc_cast_vecMul, hc', hlinear]
  funext i
  exact_mod_cast (congrFun hcast i)

/-- Integer surjectivity supplies an integer left inverse, so the
reconstruction matrix is a unit over the integers. -/
private theorem ocInverseMatrix_isUnit
    (hX : ¬ ContainsX P) :
    IsUnit (ocInverseMatrix (P := P)) := by
  classical
  have hs := ocInverseMatrix_vecMul_surjective_int hX
  choose rows hrows using
    (fun i : P => hs (fun j => if i = j then 1 else 0))
  let V : Matrix P P ℤ := fun i j => rows i j
  have hVA : V * ocInverseMatrix (P := P) = 1 := by
    ext i j
    have hi := congrFun (hrows i) j
    change
      (∑ k : P, rows i k * ocInverseMatrix (P := P) k j) =
        (if i = j then 1 else 0) at hi
    change
      (∑ k : P, rows i k * ocInverseMatrix (P := P) k j) =
        (1 : Matrix P P ℤ) i j
    simpa only [Matrix.one_apply] using hi
  have hd :
      V.det * (ocInverseMatrix (P := P)).det = 1 := by
    rw [← Matrix.det_mul, hVA, Matrix.det_one]
  apply (Matrix.isUnit_iff_isUnit_det (ocInverseMatrix (P := P))).mpr
  refine ⟨⟨(ocInverseMatrix (P := P)).det, V.det, ?_, hd⟩, rfl⟩
  simpa only [mul_comm] using hd

/-- If `P` does not contain `X`, then an explicit unimodular affine map carries the order polytope onto the chain polytope. -/
theorem unimodEquivHL_of_not_containsX (P : Type*) [Fintype P] [PartialOrder P] [DecidableEq P]
    (hX : ¬ ContainsX P) : UnimodEquivHL (orderPolytopeHL P) (chainPolytopeHL P) := by
  classical
  obtain ⟨u, hu⟩ := ocInverseMatrix_isUnit hX
  let U : Matrix P P ℤ := u.inv
  have hAU : ocInverseMatrix (P := P) * U = 1 := by
    change ocInverseMatrix (P := P) * u.inv = 1
    rw [← hu]
    exact u.val_inv
  have hUunit : IsUnit U := ⟨u⁻¹, rfl⟩
  have hdet : U.det = 1 ∨ U.det = -1 :=
    Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det U).mp hUunit)
  let w : P → ℤ := -Matrix.vecMul (ocInverseShift (P := P)) U
  let F : (P → ℝ) → (P → ℝ) :=
    fun v => Matrix.vecMul v (U.map (Int.cast : ℤ → ℝ)) +
      (fun i => (w i : ℝ))
  have hAUreal :
      (ocInverseMatrix (P := P)).map (Int.cast : ℤ → ℝ) *
          U.map (Int.cast : ℤ → ℝ) =
        (1 : Matrix P P ℝ) := by
    rw [← oc_cast_matrix_mul, hAU]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hw :
      (fun i => (w i : ℝ)) =
        -Matrix.vecMul (fun i => (ocInverseShift i : ℝ))
          (U.map (Int.cast : ℤ → ℝ)) := by
    funext i
    change
      ((-(Matrix.vecMul (ocInverseShift (P := P)) U i) : ℤ) : ℝ) =
        -(Matrix.vecMul (fun j => (ocInverseShift j : ℝ))
          (U.map (Int.cast : ℤ → ℝ)) i)
    rw [Int.cast_neg,
      congrFun (oc_cast_vecMul (ocInverseShift (P := P)) U) i]
  have hF (v : P → ℝ) :
      F v =
        Matrix.vecMul (v - (fun i => (ocInverseShift i : ℝ)))
          (U.map (Int.cast : ℤ → ℝ)) := by
    change
      Matrix.vecMul v (U.map (Int.cast : ℤ → ℝ)) +
          (fun i => (w i : ℝ)) =
        Matrix.vecMul (v - (fun i => (ocInverseShift i : ℝ)))
          (U.map (Int.cast : ℤ → ℝ))
    rw [hw, ← sub_eq_add_neg]
    funext i
    change
      (∑ j : P, v j * (U j i : ℝ)) -
          (∑ j : P, (ocInverseShift j : ℝ) * (U j i : ℝ)) =
        ∑ j : P, (v j - (ocInverseShift j : ℝ)) * (U j i : ℝ)
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hleft (b : P → ℝ) : F (ocReconstruct b) = b := by
    rw [hF, ocReconstruct_eq_affine, add_sub_cancel_right,
      Matrix.vecMul_vecMul, hAUreal, Matrix.vecMul_one]
  refine ⟨U, hdet, w, ?_⟩
  change chainPolytopeHL P = F '' orderPolytopeHL P
  ext b
  constructor
  · intro hb
    exact ⟨ocReconstruct b,
      ocReconstruct_mem_orderPolytope_of_mem_chainPolytopeHL hX hb,
      hleft b⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := ocReconstruct_surjective (P := P) v
    have hFc : F v = c := by
      rw [← hc, hleft]
    rw [hFc]
    apply (ocReconstruct_mem_orderPolytope_iff hX).mp
    rw [hc]
    exact hv

end HibiLi
