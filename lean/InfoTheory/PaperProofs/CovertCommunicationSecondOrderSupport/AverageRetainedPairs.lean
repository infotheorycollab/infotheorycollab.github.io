import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageConversePruning

/-! Fraction of good pairs surviving removal of small weight classes. -/
open Finset
open scoped BigOperators
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- With arbitrary labels, retained good pairs occupy at least the Markov
good-pair fraction less the number of labels times the class threshold. -/
theorem average_retained_pairs_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (err : α → ℝ) (f : α → β) (η ε b : ℝ)
    (hη : η < 1) (hb : 0 ≤ b) (h0 : ∀ a, 0 ≤ err a)
    (hsum : ∑ a, err a ≤ ε * Fintype.card α) :
    let good := univ.filter (fun a => err a ≤ 1-η)
    let kept := good.filter (fun a => b ≤ ((good.filter (fun x => f x = f a)).card : ℝ))
    (Fintype.card α : ℝ) - ε * Fintype.card α / (1-η) - (Fintype.card β : ℝ)*b ≤ kept.card := by
  classical
  let good := univ.filter (fun a => err a ≤ 1-η)
  let bad := univ.filter (fun a => 1-η < err a)
  let kept := good.filter (fun a => b ≤ ((good.filter (fun x => f x = f a)).card : ℝ))
  let small := good.filter (fun a => ((good.filter (fun x => f x = f a)).card : ℝ) < b)
  have hpart : (good.card : ℝ) + bad.card = Fintype.card α := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => err a ≤ 1-η)
    have h' : good.card + bad.card = Fintype.card α := by
      simpa [good,bad,not_le] using h
    exact_mod_cast h'
  have hpart' : (kept.card : ℝ) + small.card = good.card := by
    have h := card_filter_add_card_filter_not (s := good)
      (fun a => b ≤ ((good.filter (fun x => f x = f a)).card : ℝ))
    have h' : kept.card + small.card = good.card := by
      simpa [kept,small,not_le] using h
    exact_mod_cast h'
  have hbad := average_error_bad_pairs err η ε hη h0 hsum
  have hbad' : (bad.card : ℝ) ≤ ε * Fintype.card α / (1-η) := by
    apply (le_div_iff₀ (sub_pos.mpr hη)).2
    simpa [bad] using hbad
  have hsmall : (small.card : ℝ) ≤ (Fintype.card β : ℝ)*b :=
    small_fibers_card_bound good f b hb
  change (Fintype.card α : ℝ) - ε * Fintype.card α / (1-η) - (Fintype.card β : ℝ)*b ≤ kept.card
  linarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``average_retained_pairs_bound).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "average_retained_pairs_bound depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
