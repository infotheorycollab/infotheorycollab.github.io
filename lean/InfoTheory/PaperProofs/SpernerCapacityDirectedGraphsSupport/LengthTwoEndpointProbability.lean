import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalOverlapLimits
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSecondMoment

/-! Boundary probabilities implied by the finite overlap estimates. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem order_neg_power_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

private theorem endpoint_probability_nonneg {n : ℕ} (P : TournamentBits n → Prop) :
    0 ≤ randomTournamentProb n P := by
  unfold randomTournamentProb
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- At the lower rounded order, the exact second moment turns the pair
estimate into a vanishing probability of having no involution witness. -/
theorem lengthTwo_lower_bad_tendsto_of_overlap_bound {C : ℝ} (hC : 0 < C)
    (hBound : ∀ᶠ n : ℕ in atTop,
      let m := lengthTwoLowerOrder n
      lengthTwoB2 n m ≤ C * (lengthTwoMu n m ^ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) +
        lengthTwoMu n m * (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun n => randomTournamentProb n (fun ω => lengthTwoZ n (lengthTwoLowerOrder n) ω = 0))
      atTop (𝓝 0) := by
  let p (n : ℕ) := randomTournamentProb n (fun ω => lengthTwoZ n (lengthTwoLowerOrder n) ω = 0)
  change Tendsto p atTop (𝓝 0)
  let M (n : ℕ) := lengthTwoMu n (lengthTwoLowerOrder n)
  let r (n : ℕ) := (n : ℝ) ^ (-(1 / 20 : ℝ))
  let s (n : ℕ) := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hM : Tendsto M atTop atTop := lengthTwoMu_lowerOrder_tendsto
  have hr : Tendsto r atTop (𝓝 0) := order_neg_power_tendsto_zero (by norm_num)
  have hs : Tendsto s atTop (𝓝 0) := order_neg_power_tendsto_zero (by norm_num)
  have hInv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hM
  have hEnd : Tendsto (fun n => (M n)⁻¹ + C * (r n + s n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hInv.add ((hr.add hs).const_mul C)
  have hZero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hp : ∀ n, 0 ≤ p n := fun n => endpoint_probability_nonneg _
  refine hZero.squeeze' (f := p) hEnd (Eventually.of_forall hp) ?_
  filter_upwards [hBound, hM.eventually_ge_atTop 1] with n hBound hM1
  have hm : 0 < M n := zero_lt_one.trans_le hM1
  let B := lengthTwoB2 n (lengthTwoLowerOrder n)
  have hB : B ≤ C * (M n ^ 2 * r n + M n * s n) := hBound
  calc
    _ ≤ (M n + B) / M n ^ 2 :=
      lengthTwoZ_zero_prob_le (n := n) (m := lengthTwoLowerOrder n) hm
    _ ≤ (M n + C * (M n ^ 2 * r n + M n * s n)) / M n ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hB) (sq_nonneg _)
    _ = (M n)⁻¹ + C * (r n + s n / M n) := by field_simp [hm.ne']
    _ ≤ _ := by
      have hs0 : 0 ≤ s n := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hDist : s n / M n ≤ s n := (div_le_iff₀ hm).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 hs0)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDist) hC.le)

/-- At the upper excluded order, the two means and the finite union bound
force the upper-tail probability to vanish. -/
theorem lengthTwo_upper_bad_tendsto_of_overlap_bound {C : ℝ}
    (hBound : ∀ᶠ n : ℕ in atTop,
      let m := lengthTwoUpperExcludedOrder n
      lengthTwoNonInvolutiveSum n m ≤ C * (lengthTwoNu n m + lengthTwoMu n m * (n : ℝ) ^ (-(1 / 4 : ℝ)))) :
    Tendsto (fun n => randomTournamentProb n (fun ω =>
      lengthTwoUpperExcludedOrder n ≤ spernerMaxCode (tournamentOfBits n ω) 2)) atTop (𝓝 0) := by
  let m := lengthTwoUpperExcludedOrder
  let p (n : ℕ) := randomTournamentProb n (fun ω =>
    m n ≤ spernerMaxCode (tournamentOfBits n ω) 2)
  change Tendsto p atTop (𝓝 0)
  let r (n : ℕ) := (n : ℝ) ^ (-(1 / 4 : ℝ))
  obtain ⟨hMu, hNu⟩ := lengthTwo_means_upperExcludedOrder_tendsto
  have hr : Tendsto r atTop (𝓝 0) := order_neg_power_tendsto_zero (by norm_num)
  have hUpper : Tendsto (fun n => lengthTwoMu n (m n) + C *
      (lengthTwoNu n (m n) + lengthTwoMu n (m n) * r n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hMu.add ((hNu.add (hMu.mul hr)).const_mul C)
  have hZero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hp : ∀ n, 0 ≤ p n := fun n => endpoint_probability_nonneg _
  refine hZero.squeeze' (f := p) hUpper (Eventually.of_forall hp) ?_
  filter_upwards [hBound] with n hBound
  have hm : 1 ≤ m n := by unfold m lengthTwoUpperExcludedOrder; omega
  exact (lengthTwo_upper_tail_prob_le (n := n) (m := m n) hm).trans (add_le_add le_rfl hBound)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
