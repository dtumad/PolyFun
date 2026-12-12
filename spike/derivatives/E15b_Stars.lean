import Mathlib

/-!
# Experiment 15, second family (spike): coordinate stars

Spike file, not library code. The answers are vectors `(i : ι) → X i`. A star has a centre and, on
each coordinate line through the centre, `k i` points that include the centre. This is the family
behind coordinate-wise special soundness.

`starFree_card`: a set of vectors that contains no star has at most
`∑ i, (k i - 1) * (number of lines in direction i)` elements. `starFree_density`: as a fraction of
all vectors this is at most `∑ i, (k i - 1) / card (X i)`. This number is the `obs` of the
threshold of experiment 15 for uniform weights, and it is the only thing the family supplies.
-/

namespace Spike

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The vectors that agree with `x` away from coordinate `i`. -/
def line (i : ι) (x : (i : ι) → X i) : Finset ((i : ι) → X i) :=
  univ.filter fun y => ∀ j, j ≠ i → y j = x j

/-- A star: a centre and, on each coordinate line through it, `k i` points that include the
centre. -/
structure Star (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (k : ι → ℕ) where
  centre : (i : ι) → X i
  arm : ι → Finset ((i : ι) → X i)
  arm_subset : ∀ i, arm i ⊆ line i centre
  centre_mem : ∀ i, centre ∈ arm i
  card_arm : ∀ i, (arm i).card = k i

/-- Forget coordinate `i`. Its fibres are the lines in direction `i`. -/
def dropCoord (i : ι) (x : (i : ι) → X i) : (j : {j // j ≠ i}) → X j := fun j => x j

/-- A set of vectors that contains no star has at most `k i - 1` points on some line through
each of its points, so it is covered by `ι` sets, each with at most `k i - 1` points per line. -/
theorem starFree_card (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) (G : Finset ((i : ι) → X i))
    (hG : ∀ s : Star X k, ∃ i, ¬ s.arm i ⊆ G) :
    G.card ≤ ∑ i, (k i - 1) * Fintype.card ((j : {j // j ≠ i}) → X j) := by
  classical
  -- The points of `G` with few points of `G` on their line in direction `i`.
  let poor : ι → Finset ((i : ι) → X i) := fun i => G.filter fun x => (G ∩ line i x).card < k i
  have hcover : G ⊆ univ.biUnion poor := by
    intro x hx
    by_contra hnot
    have hall : ∀ i, k i ≤ (G ∩ line i x).card := by
      intro i
      by_contra hlt
      exact hnot (mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hx, not_le.1 hlt⟩⟩)
    have hxline : ∀ i, ({x} : Finset _) ⊆ G ∩ line i x := fun i =>
      singleton_subset_iff.2 (mem_inter.2 ⟨hx, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩⟩)
    choose arm harm using fun i =>
      exists_subsuperset_card_eq (hxline i) (by simpa using hk i) (hall i)
    obtain ⟨i, hi⟩ := hG
      { centre := x
        arm := arm
        arm_subset := fun i => (harm i).2.1.trans inter_subset_right
        centre_mem := fun i => singleton_subset_iff.1 (harm i).1
        card_arm := fun i => (harm i).2.2 }
    exact hi ((harm i).2.1.trans inter_subset_left)
  have hpoor : ∀ i, (poor i).card ≤ (k i - 1) * Fintype.card ((j : {j // j ≠ i}) → X j) := by
    intro i
    refine (card_le_mul_card_image (f := dropCoord i) (poor i) (k i - 1) ?_).trans
      (Nat.mul_le_mul_left _ (card_le_univ _))
    intro a ha
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 ha
    have hx₀' := (mem_filter.1 hx₀).2
    refine (card_le_card ?_).trans (Nat.le_sub_one_of_lt hx₀')
    intro x hx
    obtain ⟨hxp, hxa⟩ := mem_filter.1 hx
    refine mem_inter.2 ⟨(mem_filter.1 hxp).1, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩⟩
    exact congrFun hxa ⟨j, hj⟩
  calc G.card ≤ (univ.biUnion poor).card := card_le_card hcover
    _ ≤ ∑ i, (poor i).card := card_biUnion_le
    _ ≤ ∑ i, (k i - 1) * Fintype.card ((j : {j // j ≠ i}) → X j) :=
      sum_le_sum fun i _ => hpoor i

/-- The number of vectors is the size of one coordinate times the number of lines in its
direction. -/
theorem card_eq_mul_lines (i : ι) :
    Fintype.card ((i : ι) → X i) =
      Fintype.card (X i) * Fintype.card ((j : {j // j ≠ i}) → X j) := by
  rw [Fintype.card_congr (Equiv.piSplitAt i X), Fintype.card_prod]

/-- As a fraction of all vectors, a set that contains no star has at most
`∑ i, (k i - 1) / card (X i)`. -/
theorem starFree_density [∀ i, Nonempty (X i)] (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (G : Finset ((i : ι) → X i)) (hG : ∀ s : Star X k, ∃ i, ¬ s.arm i ⊆ G) :
    (G.card : ℝ) / Fintype.card ((i : ι) → X i) ≤
      ∑ i, ((k i : ℝ) - 1) / Fintype.card (X i) := by
  have hN : (0 : ℝ) < Fintype.card ((i : ι) → X i) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN, Finset.sum_mul]
  have h := starFree_card k hk G hG
  calc (G.card : ℝ) ≤ ((∑ i, (k i - 1) * Fintype.card ((j : {j // j ≠ i}) → X j) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = ∑ i, ((k i : ℝ) - 1) / Fintype.card (X i) * Fintype.card ((i : ι) → X i) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (0 : ℝ) < Fintype.card (X i) := by exact_mod_cast Fintype.card_pos
        rw [card_eq_mul_lines i, Nat.cast_sub (hk i)]
        push_cast
        field_simp

section Axioms

#print axioms starFree_card
#print axioms starFree_density

end Axioms

end Spike
