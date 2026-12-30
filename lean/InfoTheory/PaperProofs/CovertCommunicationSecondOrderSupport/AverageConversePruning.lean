import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV

/-! Finite counting ingredients for the average-error converse. -/
open Finset
open scoped BigOperators
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- If the total error is at most ε times the population size, the number of
pairs whose error exceeds 1−η is bounded by Markov's inequality. -/
theorem average_error_bad_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (err : α → ℝ) (η ε : ℝ) (hη : η < 1)
    (h0 : ∀ a, 0 ≤ err a)
    (hsum : ∑ a, err a ≤ ε * Fintype.card α) :
    ((univ.filter (fun a => 1-η < err a)).card : ℝ) * (1-η) ≤
      ε * Fintype.card α := by
  classical
  let bad := univ.filter (fun a => 1-η < err a)
  have hb : (bad.card : ℝ) * (1-η) ≤ ∑ a ∈ bad, err a := by
    calc
      _ = ∑ _a ∈ bad, (1-η) := by simp; ring
      _ ≤ ∑ a ∈ bad, err a := by
        apply sum_le_sum
        intro a ha
        exact le_of_lt (mem_filter.mp ha).2
  have hs : ∑ a ∈ bad, err a ≤ ∑ a, err a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun a _ _ => h0 a)
  exact hb.trans (hs.trans hsum)

/-- Removing all small fibers loses at most the number of possible labels
times the fiber threshold. This holds for arbitrary real thresholds. -/
theorem small_fibers_card_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β) (b : ℝ)
    (hb : 0 ≤ b) :
    ((s.filter (fun a => ((s.filter (fun x => f x = f a)).card : ℝ) < b)).card : ℝ) ≤
      (Fintype.card β : ℝ) * b := by
  classical
  let small := s.filter (fun a => ((s.filter (fun x => f x = f a)).card : ℝ) < b)
  have hcard : small.card = ∑ y : β, (small.filter (fun x => f x = y)).card := by
    exact card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))
  have hfiber (y : β) : ((small.filter (fun x => f x = y)).card : ℝ) ≤ b := by
    by_cases he : (small.filter (fun x => f x = y)).Nonempty
    · obtain ⟨x,hx⟩ := he
      have hxsmall : x ∈ small := (mem_filter.mp hx).1
      have hxy : f x = y := (mem_filter.mp hx).2
      have hlt : ((s.filter (fun z => f z = y)).card : ℝ) < b := by
        have hx' := (mem_filter.mp hxsmall).2
        simpa [hxy] using hx'
      have hsub : small.filter (fun z => f z = y) ⊆ s.filter (fun z => f z = y) := by
        intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hlt.le
    · have hz : (small.filter (fun x => f x = y)).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      simpa [hz] using hb
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ _y : β, b := sum_le_sum (fun y _ => hfiber y)
    _ = _ := by simp

open Lean in
run_cmd do
  for decl in #[``average_error_bad_pairs, ``small_fibers_card_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
