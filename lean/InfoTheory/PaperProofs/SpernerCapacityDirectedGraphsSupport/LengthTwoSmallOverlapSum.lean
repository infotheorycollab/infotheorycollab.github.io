import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCandidateOverlapCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRestrictedMatching

/-! Sum the actual joint probabilities in the small-overlap regime. -/

noncomputable section

open Filter
open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem lengthTwoR_le_quarter_square (b : ℕ) : (lengthTwoR b : ℝ) ≤ (b : ℝ) ^ 2 / 4 := by
  have h : 4 * lengthTwoR b ≤ b * b := by
    unfold lengthTwoR
    have h₁ := Nat.div_mul_le_self ((b - 1) * (b - 1)) 4
    have h₂ := Nat.mul_le_mul (Nat.sub_le b 1) (Nat.sub_le b 1)
    omega
  have h' : (4 : ℝ) * lengthTwoR b ≤ (b : ℝ) * (b : ℝ) := by exact_mod_cast h
  nlinarith only [h']

/-- Convert a uniform joint-probability bound on a subfamily of an overlap
fiber into a bound on its actual contribution to the sum. -/
theorem lengthTwoOverlap_subfamily_sum_le {n m : ℕ} (a : lengthTwoCandidates n m)
    (hm : m < n) {b : ℕ} (hb : b ≤ m) (F : Finset (lengthTwoCandidates n m))
    (hSub : F ⊆ lengthTwoDistinctOverlapFiber a b) (e : ℝ)
    (hJoint : ∀ c ∈ F,
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω) ≤
        (2 : ℝ) ^ e / (2 : ℝ) ^ (2 * lengthTwoR m)) :
    (∑ c ∈ F, randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
      ((lengthTwoCandidates n m).card : ℝ) / (2 : ℝ) ^ (2 * lengthTwoR m) *
        ((((m : ℝ) ^ 2) / ((n : ℝ) - (m : ℝ))) ^ b * (2 : ℝ) ^ e) := by
  let Q := (2 : ℝ) ^ e / (2 : ℝ) ^ (2 * lengthTwoR m)
  have hCard : (F.card : ℝ) ≤ (lengthTwoDistinctOverlapFiber a b).card := by exact_mod_cast Finset.card_le_card hSub
  have hCount : (F.card : ℝ) ≤ ((lengthTwoCandidates n m).card : ℝ) *
      (((m : ℝ) ^ 2) / ((n : ℝ) - (m : ℝ))) ^ b :=
    hCard.trans ((lengthTwoDistinctOverlapFiber_card_le_ratio a hm.le hb).trans
      (mul_le_mul_of_nonneg_left (lengthTwo_overlap_ratio_le hm hb) (Nat.cast_nonneg _)))
  calc
    _ ≤ ∑ _c ∈ F, Q := Finset.sum_le_sum hJoint
    _ = (F.card : ℝ) * Q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((lengthTwoCandidates n m).card : ℝ) * (((m : ℝ) ^ 2) / ((n : ℝ) - (m : ℝ))) ^ b) * Q :=
      mul_le_mul_of_nonneg_right hCount (by dsimp only [Q]; positivity)
    _ = _ := by unfold Q; ring

/-- The actual joint probabilities of one overlap fiber are bounded by
its support frequency and the corresponding parity-rank discount. -/
theorem lengthTwoDistinctOverlapFiber_sum_le {n m : ℕ} (a : lengthTwoCandidates n m)
    (hm : m < n) {b : ℕ} (hb : b ≤ m) :
    (∑ c ∈ lengthTwoDistinctOverlapFiber a b,
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
      ((lengthTwoCandidates n m).card : ℝ) / (2 : ℝ) ^ (2 * lengthTwoR m) *
        ((((m : ℝ) ^ 2) / ((n : ℝ) - (m : ℝ))) ^ b * (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4)) := by
  let F := lengthTwoDistinctOverlapFiber a b
  let Q := (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4) / (2 : ℝ) ^ (2 * lengthTwoR m)
  have hJoint (c : lengthTwoCandidates n m) (hc : c ∈ F) :
      randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω) ≤ Q := by
    have hEq : (a.val.1.val ∩ c.val.1.val).card = b := (Finset.mem_filter.mp hc).2
    have hd : (lengthTwoAgreement a.val c.val).card ≤ b := by
      rw [← hEq]
      exact Finset.card_le_card (lengthTwoAgreement_subset_inter a.val c.val)
    have hD : (lengthTwoR (lengthTwoAgreement a.val c.val).card : ℝ) ≤ (b : ℝ) ^ 2 / 4 := by
      exact (lengthTwoR_le_quarter_square _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) _) (by norm_num))
    have h := lengthTwoCandidate_joint_prob_le a.val c.val a.property c.property
    dsimp only at h
    rw [hEq] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hD, lengthTwoR_le_quarter_square b]
  exact lengthTwoOverlap_subfamily_sum_le a hm hb F (fun _ h => h) ((b : ℝ) ^ 2 / 4) hJoint

/-- The small-overlap contribution to the true distinct-pair sum is at
most `2 μ² n^(-1/20)` for centered orders. -/
theorem eventually_lengthTwo_smallOverlap_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let S := (Finset.range (m n + 1)).filter (fun (b : ℕ) => 2 ≤ b ∧ (b : ℝ) ≤ (19 / 20 : ℝ) * (m n : ℝ))
      (∑ a : lengthTwoCandidates n (m n), ∑ b ∈ S, ∑ c ∈ lengthTwoDistinctOverlapFiber a b,
        randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        lengthTwoMu n (m n) ^ 2 * (2 * (n : ℝ) ^ (-(1 / 20 : ℝ))) := by
  filter_upwards [eventually_lengthTwo_smallOverlap_sum_le hm, eventually_lengthTwoCenteredOrder_size hm]
    with n hSum hSize
  intro S
  let N := (lengthTwoCandidates n (m n)).card
  let R := lengthTwoR (m n)
  let U (b : ℕ) := (((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ))) ^ b * (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4)
  have hlt : m n < n := by omega
  have hMean : lengthTwoMu n (m n) = (N : ℝ) / (2 : ℝ) ^ R := lengthTwoMu_eq_card_div n (m n)
  have hS : (∑ b ∈ S, U b) ≤ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
    hSum S (fun _ hb => (Finset.mem_filter.mp hb).2)
  calc
    _ ≤ ∑ _a : lengthTwoCandidates n (m n), ∑ b ∈ S, ((N : ℝ) / (2 : ℝ) ^ (2 * R)) * U b :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
        lengthTwoDistinctOverlapFiber_sum_le a hlt (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))
    _ = ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (2 * R))) * (∑ b ∈ S, U b) := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    _ ≤ ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (2 * R))) * (2 * (n : ℝ) ^ (-(1 / 20 : ℝ))) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
      rw [hMean, two_mul, pow_add, div_pow, pow_two]
      ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
