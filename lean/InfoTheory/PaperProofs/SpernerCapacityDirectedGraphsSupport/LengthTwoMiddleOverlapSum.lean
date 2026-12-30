import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSmallOverlapSum
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMiddleOverlap

/-! Sum the joint probabilities at large overlap and low agreement. -/

noncomputable section

open Filter
open scoped BigOperators Topology Classical
open InfoTheory (log2)
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The low-agreement part of one large-overlap fiber. -/
def lengthTwoMiddleOverlapFiber {n m : ℕ} (a : lengthTwoCandidates n m) (b : ℕ) :
    Finset (lengthTwoCandidates n m) :=
  (lengthTwoDistinctOverlapFiber a b).filter fun c =>
    ((lengthTwoAgreement a.val c.val).card : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ)

/-- The pair contribution in the middle range satisfies the same final
reciprocal-power bound as the small-overlap range. -/
theorem eventually_lengthTwo_middleOverlap_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let S := (Finset.range (m n + 1)).filter (fun (b : ℕ) => (19 / 20 : ℝ) * (m n : ℝ) < (b : ℝ))
      (∑ a : lengthTwoCandidates n (m n), ∑ b ∈ S, ∑ c ∈ lengthTwoMiddleOverlapFiber a b,
        randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        lengthTwoMu n (m n) ^ 2 * (2 * (n : ℝ) ^ (-(1 / 20 : ℝ))) := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 100 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_middleOverlap_term_le hm, eventually_lengthTwoCenteredOrder_size hm,
    (lengthTwoCenteredOrder_tendsto hm).eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4)),
    hLog.eventually_ge_atTop 3, hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hTerm hSize hRatio hL hDecay S
  let N := (lengthTwoCandidates n (m n)).card
  let R := lengthTwoR (m n)
  let D := ⌊(9 / 10 : ℝ) * (m n : ℝ)⌋₊
  let r := (n : ℝ) ^ (-(1 / 100 : ℝ))
  let E (b : ℕ) := (b : ℝ) ^ 2 / 6 + (D : ℝ) ^ 2 / 12
  have hlt : m n < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : 3 * log2 (n : ℝ) ≤ (m n : ℝ) := ((lt_div_iff₀ (by linarith : 0 < log2 (n : ℝ))).mp hRatio).le
  have hD : (D : ℝ) ≤ (9 / 10 : ℝ) * (m n : ℝ) := Nat.floor_le (by positivity)
  have hI (b : ℕ) (hb : b ∈ S) := Finset.mem_filter.mp hb
  have hLower (b : ℕ) (hb : b ∈ S) : 5 ≤ b := by
    exact_mod_cast (show (5 : ℝ) ≤ b by linarith only [(hI b hb).2, hM, hL])
  have hPow (b : ℕ) : r ^ b = (n : ℝ) ^ (-(b : ℝ) / 100) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hSum (a : lengthTwoCandidates n (m n)) (b : ℕ) (hb : b ∈ S) :
      (∑ c ∈ lengthTwoMiddleOverlapFiber a b,
        randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.val ω ∧ lengthTwoCandidateEvent c.val ω)) ≤
        ((N : ℝ) / (2 : ℝ) ^ (2 * R)) * r ^ b := by
    obtain ⟨hbRange, hbHigh⟩ := hI b hb
    have hbM := Nat.le_of_lt_succ (Finset.mem_range.mp hbRange)
    have hDb : (D : ℝ) ≤ b := by linarith only [hD, hbHigh, Nat.cast_nonneg (α := ℝ) (m n)]
    have hDSq := pow_le_pow_left₀ (Nat.cast_nonneg D) hDb 2
    have hBound := lengthTwoOverlap_subfamily_sum_le a hlt hbM (lengthTwoMiddleOverlapFiber a b)
      (Finset.filter_subset _ _) (E b) (by
      intro c hc
      obtain ⟨hFiber, hAgree⟩ := Finset.mem_filter.mp hc
      have hdD := Nat.le_floor hAgree
      have hOverlap := (Finset.mem_filter.mp hFiber).2
      have h := lengthTwoCandidate_joint_prob_le a.val c.val a.property c.property
      dsimp only at h
      rw [hOverlap] at h
      refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hSmall := lengthTwoR_le_quarter_square b
      have hAgree' := lengthTwoR_le_quarter_square (lengthTwoAgreement a.val c.val).card
      have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (lengthTwoAgreement a.val c.val).card)
        (by exact_mod_cast hdD : ((lengthTwoAgreement a.val c.val).card : ℝ) ≤ D) 2
      unfold E
      nlinarith only [hSmall, hAgree', hSq, hDSq])
    refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hPow b]
    exact hTerm b D (E b) hbM hbHigh hD le_rfl
  have hSeries : (∑ b ∈ S, r ^ b) ≤ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    refine (lengthTwo_geometric_sum_le_of_ge S 5 (r := r) (by positivity) hDecay hLower).trans_eq ?_
    rw [hPow 5]
    norm_num
  have hMean : lengthTwoMu n (m n) = (N : ℝ) / (2 : ℝ) ^ R := lengthTwoMu_eq_card_div n (m n)
  calc
    _ ≤ ∑ _a : lengthTwoCandidates n (m n), ∑ b ∈ S, ((N : ℝ) / (2 : ℝ) ^ (2 * R)) * r ^ b :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => hSum a b hb
    _ = ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (2 * R))) * (∑ b ∈ S, r ^ b) := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    _ ≤ ((N : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (2 * R))) * (2 * (n : ℝ) ^ (-(1 / 20 : ℝ))) :=
      mul_le_mul_of_nonneg_left hSeries (by positivity)
    _ = _ := by rw [hMean, two_mul, pow_add, div_pow, pow_two]; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
