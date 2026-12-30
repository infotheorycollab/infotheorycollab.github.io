import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds

/-! Warden total variation after removing a fraction of the uniform key-message pairs. -/

open InfoTheory Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {A Z : Type*} [DecidableEq A] [Fintype Z]

/-- The uniform mixture of a nonempty finite collection of output laws. -/
def uniformWardenMixture (Q : A → ProbDist Z) (S : Finset A) (hS : S.Nonempty) :
    ProbDist Z where
  pmf z := (∑ a ∈ S, (Q a).pmf z) / S.card
  nonneg z := div_nonneg (sum_nonneg fun a _ => (Q a).nonneg z) (Nat.cast_nonneg _)
  sum_one := by
    rw [← sum_div, sum_comm]
    have hmass (a : A) : (∑ z, (Q a).pmf z) = 1 := (Q a).sum_one
    simp_rw [hmass]
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact (Nat.cast_pos.mpr hS.card_pos : (0 : ℝ) < S.card).ne'

/-- Removing codewords from the uniform mixture costs at most their original
mass in total variation. The index distinguishes even duplicate codewords. -/
theorem prunedWarden_tv (Q : A → ProbDist Z) {S T : Finset A}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ⊆ T) :
    finiteTV (uniformWardenMixture Q S hS).pmf (uniformWardenMixture Q T hT).pmf ≤
      ((T \ S).card : ℝ) / T.card := by
  rw [finiteTV_eq_null_shortfall]
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hmono : (S.card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card hST)
  calc
    _ ≤ ∑ z, (∑ a ∈ T \ S, (Q a).pmf z) / (T.card : ℝ) := by
      refine sum_le_sum fun z _ => max_le ?_ ?_
      · change (∑ a ∈ T, (Q a).pmf z) / (T.card : ℝ) -
          (∑ a ∈ S, (Q a).pmf z) / (S.card : ℝ) ≤ _
        have hadd : (∑ a ∈ T \ S, (Q a).pmf z) + (∑ a ∈ S, (Q a).pmf z) =
            ∑ a ∈ T, (Q a).pmf z := sum_sdiff hST
        have hden := div_le_div_of_nonneg_left
          (sum_nonneg (s := S) fun a _ => (Q a).nonneg z) hSpos hmono
        rw [← hadd, add_div]
        linarith only [hden]
      · exact div_nonneg (sum_nonneg fun a _ => (Q a).nonneg z) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← sum_div, sum_comm]
      have hmass (a : A) : (∑ z, (Q a).pmf z) = 1 := (Q a).sum_one
      simp_rw [hmass]
      rw [sum_const, nsmul_eq_mul, mul_one]

/-- Reindexing the retained key-message pairs preserves the same
total-variation penalty. -/
theorem embeddedWarden_tv {B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : B → ProbDist Z) (e : A ↪ B) :
    finiteTV
      (fun z => (∑ a, (Q (e a)).pmf z) / Fintype.card A)
      (fun z => (∑ b, (Q b).pmf z) / Fintype.card B) ≤
        1 - (Fintype.card A : ℝ) / Fintype.card B := by
  classical
  let S := univ.map e
  have hS : S.Nonempty := univ_nonempty.map
  have hT : (univ : Finset B).Nonempty := univ_nonempty
  have hsub : S ⊆ univ := subset_univ _
  have hfull : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := prunedWarden_tv Q hS hT hsub
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    card_univ, sub_div, div_self hfull] at h
  simpa [uniformWardenMixture, S, sum_map] using h

end

open Lean in
run_cmd do
  for decl in #[``uniformWardenMixture, ``prunedWarden_tv, ``embeddedWarden_tv] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
