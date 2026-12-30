import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Finite sum refinements for the length-two overlap estimates. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A nonnegative finite sum is bounded by a sum over any family containing its
fibers at the appropriate indices. -/
theorem lengthTwo_sum_le_fibers {α ι : Type*} (s : Finset α) (I : Finset ι)
    (index : α → ι) (fiber : ι → Finset α) (weight : α → ℝ)
    (hWeight : ∀ a, 0 ≤ weight a)
    (hIndex : ∀ a ∈ s, index a ∈ I)
    (hFiber : ∀ i ∈ I, ∀ a ∈ s, index a = i → a ∈ fiber i) :
    (∑ a ∈ s, weight a) ≤ ∑ i ∈ I, ∑ a ∈ fiber i, weight a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hIndex weight]
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hFiber i hi a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    (fun a _ _ => hWeight a)

/-- Refine a nonnegative finite sum first by one index and then by a second,
whose permitted values may depend on the first. -/
theorem lengthTwo_sum_le_nested_fibers {α ι κ : Type*} (s : Finset α) (I : Finset ι)
    (J : ι → Finset κ) (first : α → ι) (second : α → κ)
    (fiber : ι → κ → Finset α) (weight : α → ℝ) (hWeight : ∀ a, 0 ≤ weight a)
    (hFirst : ∀ a ∈ s, first a ∈ I) (hSecond : ∀ a ∈ s, second a ∈ J (first a))
    (hFiber : ∀ a ∈ s, a ∈ fiber (first a) (second a)) :
    (∑ a ∈ s, weight a) ≤ ∑ i ∈ I, ∑ j ∈ J i, ∑ a ∈ fiber i j, weight a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hFirst weight]
  apply Finset.sum_le_sum
  intro i _
  apply lengthTwo_sum_le_fibers _ (J i) second (fiber i) weight hWeight
  · intro a ha
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
    rw [← hi]
    exact hSecond a ha
  · intro j _ a ha hj
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
    rw [← hi, ← hj]
    exact hFiber a ha

/-- Split a finite sum into the first regime, the remaining terms satisfying
the second regime, and the remainder. -/
theorem lengthTwo_sum_three_regimes {α : Type*} (s : Finset α) (P Q : α → Prop)
    (weight : α → ℝ) :
    (∑ a ∈ s, weight a) =
      (∑ a ∈ s.filter P, weight a) +
      (∑ a ∈ (s.filter fun a => ¬ P a).filter Q, weight a) +
      (∑ a ∈ (s.filter fun a => ¬ P a).filter (fun a => ¬ Q a), weight a) := by
  classical
  rw [add_assoc, Finset.sum_filter_add_sum_filter_not (s.filter (fun a => ¬ P a)) Q weight,
    Finset.sum_filter_add_sum_filter_not s P weight]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
