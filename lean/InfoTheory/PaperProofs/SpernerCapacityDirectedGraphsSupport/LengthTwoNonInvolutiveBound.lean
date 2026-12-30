import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoFiniteFibers
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoHighShortCycleSum
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialOverlapSum

/-! Bound the remaining partial-bijection witnesses in the length-two argument. -/

noncomputable section

open Filter
open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Inconsistent partial bijections contribute zero. Every consistent
non-involutive witness lies in one of the three bounded overlap regimes. -/
private theorem lengthTwo_nonInvolutive_regimes (n m : ℕ) :
    let S := (Finset.range (m + 1)).filter (fun (b : ℕ) => (b : ℝ) ≤ (19 / 20 : ℝ) * m)
    let M := (Finset.range (m + 1)).filter (fun (b : ℕ) => (19 / 20 : ℝ) * m < (b : ℝ))
    let H := (Finset.range (m + 1)).filter (fun t => 1 ≤ t ∧ (9 / 10 : ℝ) * m < ((m - t : ℕ) : ℝ))
    lengthTwoNonInvolutiveSum n m ≤
      (∑ b ∈ S, ∑ a : LengthTwoPartialOverlapSubtype n m b lengthTwoNonInvolutive,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) +
      (∑ b ∈ M, ∑ a : LengthTwoPartialOverlapSubtype n m b lengthTwoMiddleRegime,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) +
      ∑ t ∈ H, ∑ u ∈ Finset.range (t + 1),
        ∑ a : LengthTwoConsistentPartialFiber n m (m - u) (m - t),
          randomTournamentProb n (lengthTwoPartialEvent a.val) := by
  intro S M H
  let A := LengthTwoPartialCandidate n m
  let F := Finset.univ.filter (fun a : A => lengthTwoNonInvolutive a)
  let good (a : A) := ∃ ω, lengthTwoPartialEvent a ω
  let w (a : A) := randomTournamentProb n (lengthTwoPartialEvent a)
  let overlap (a : A) := (a.1.val ∩ a.2.1.val).card
  let short (a : A) := (lengthTwoPartialShortSet a).card
  let P (a : A) := (overlap a : ℝ) ≤ (19 / 20 : ℝ) * m
  let Q (a : A) := (short a : ℝ) ≤ (9 / 10 : ℝ) * m
  have hW (a : A) : 0 ≤ w a := by unfold w randomTournamentProb; positivity
  have hZero (a : A) (ha : ¬ good a) : w a = 0 := by
    have hImpossible (ω : TournamentBits n) : ¬ lengthTwoPartialEvent a ω := fun h => ha ⟨ω, h⟩
    simp [w, randomTournamentProb, hImpossible]
  have hErase : (∑ a ∈ F.filter good, w a) = ∑ a ∈ F, w a :=
    Finset.sum_subset (Finset.filter_subset _ _) fun a ha hn =>
      hZero a (fun hg => hn (Finset.mem_filter.mpr ⟨ha, hg⟩))
  have hb (a : A) : overlap a ≤ m := by
    have h : overlap a ≤ a.1.val.card := Finset.card_le_card Finset.inter_subset_left
    exact h.trans_eq (Finset.mem_powersetCard.mp a.1.property).2
  have hd (a : A) : short a ≤ overlap a := by
    apply Finset.card_le_card
    change lengthTwoPartialShortSet a ⊆ a.1.val ∩ a.2.1.val
    rw [← lengthTwoPartialOverlap_eq a]
    exact partialReversalShortVertices_subset_overlap _ _
  have hSmall (b : ℕ) :
      (∑ a : LengthTwoPartialOverlapSubtype n m b lengthTwoNonInvolutive,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) =
      ∑ a ∈ Finset.univ.filter (fun a : A => (a.2.1.val ∩ a.1.val).card = b ∧
        lengthTwoNonInvolutive a), w a := by
    symm
    apply Finset.sum_subtype _ _ w
    simp
  have hMiddle (b : ℕ) :
      (∑ a : LengthTwoPartialOverlapSubtype n m b lengthTwoMiddleRegime,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) =
      ∑ a ∈ Finset.univ.filter (fun a : A => (a.2.1.val ∩ a.1.val).card = b ∧
        lengthTwoMiddleRegime a), w a := by
    symm
    apply Finset.sum_subtype _ _ w
    simp
  have hHigh (b d : ℕ) :
      (∑ a : LengthTwoConsistentPartialFiber n m b d,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) =
      ∑ a ∈ Finset.univ.filter (fun a : A => overlap a = b ∧ short a = d ∧ good a),
        w a := by
    symm
    apply Finset.sum_subtype _ _ w
    simp [overlap, short, good]
  change (∑ a ∈ F, w a) ≤ _
  rw [← hErase, lengthTwo_sum_three_regimes (F.filter good) P Q w]
  simp_rw [hSmall, hMiddle, hHigh]
  apply add_le_add
  · apply add_le_add
    · apply lengthTwo_sum_le_fibers _ S overlap _ w hW
      · intro a ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb a)), (Finset.mem_filter.mp ha).2⟩
      · intro b _ a ha heq
        obtain ⟨hGood, _⟩ := Finset.mem_filter.mp ha
        have hNon := (Finset.mem_filter.mp (Finset.mem_filter.mp hGood).1).2
        have hComm : (a.2.1.val ∩ a.1.val).card = overlap a := by
          change (a.2.1.val ∩ a.1.val).card = (a.1.val ∩ a.2.1.val).card
          rw [Finset.inter_comm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hComm.trans heq, hNon⟩
    · apply lengthTwo_sum_le_fibers _ M overlap _ w hW
      · intro a ha
        have hnP := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb a)), lt_of_not_ge hnP⟩
      · intro b _ a ha heq
        obtain ⟨hRest, hQ⟩ := Finset.mem_filter.mp ha
        have hGood := (Finset.mem_filter.mp hRest).1
        have hNon := (Finset.mem_filter.mp (Finset.mem_filter.mp hGood).1).2
        have hComm : (a.2.1.val ∩ a.1.val).card = overlap a := by
          change (a.2.1.val ∩ a.1.val).card = (a.1.val ∩ a.2.1.val).card
          rw [Finset.inter_comm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hComm.trans heq, hNon, hQ⟩
  · apply lengthTwo_sum_le_nested_fibers _ H (fun t => Finset.range (t + 1))
      (fun a => m - short a) (fun a => m - overlap a) _ w hW
    · intro a ha
      obtain ⟨hRest, hnQ⟩ := Finset.mem_filter.mp ha
      have hGood := (Finset.mem_filter.mp hRest).1
      have hNon := (Finset.mem_filter.mp (Finset.mem_filter.mp hGood).1).2
      have hm : short a < m := lengthTwoPartialShort_card_lt_of_nonInvolutive a hNon
      have heq : m - (m - short a) = short a := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by rw [heq]; exact lt_of_not_ge hnQ⟩
    · intro a _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_left (hd a) m))
    · intro a ha
      have hGood := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hbEq : overlap a = m - (m - overlap a) := by have h := hb a; omega
      have hdEq : short a = m - (m - short a) := by have h := (hd a).trans (hb a); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbEq, hdEq, (Finset.mem_filter.mp hGood).2⟩

/-- The total non-involutive witness probability has the uniform quantitative
bound needed for the critical and upper threshold. -/
theorem eventually_lengthTwo_nonInvolutive_bound {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, lengthTwoNonInvolutiveSum n (m n) ≤
      (4 * Real.exp 1 + 8) * (lengthTwoNu n (m n) +
        lengthTwoMu n (m n) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  filter_upwards [eventually_lengthTwo_smallPartialOverlap_actual_sum_le hm,
    eventually_lengthTwo_middlePartialOverlap_actual_sum_le hm,
    eventually_lengthTwo_highShortCycle_actual_sum_le hm,
    eventually_lengthTwo_disjointProxy_le hm] with n hS hM hH hProxy
  have h := (lengthTwo_nonInvolutive_regimes n (m n)).trans (add_le_add (add_le_add hS hM) hH)
  have hNu : 0 ≤ lengthTwoNu n (m n) := by unfold lengthTwoNu; positivity
  have hMu : 0 ≤ lengthTwoMu n (m n) := by unfold lengthTwoMu; positivity
  have hPow : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hExtra := mul_nonneg (show 0 ≤ 4 * Real.exp 1 by positivity) (mul_nonneg hMu hPow)
  nlinarith only [h, hProxy, hNu, hExtra]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
