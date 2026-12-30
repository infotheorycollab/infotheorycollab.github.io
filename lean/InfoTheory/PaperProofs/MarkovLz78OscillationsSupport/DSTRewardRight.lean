import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-!
# Exact Poisson renewal rewards above the ramp

In logarithmic coordinates the affine Poisson equations give the normalized
residual explicitly. Above the ramp, the depth baseline contributes one
and the mark baseline contributes zero.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem renewalOp_normalized_dst {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (i : Fin s) (x : ℝ) :
    renewalOp M (fun j y => F j (Real.exp y) / Real.exp y) i x =
      (∑ j, F j (M.P i j * Real.exp x)) / Real.exp x := by
  unfold renewalOp
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := M.pos i j
  have hexp : Real.exp (x - M.cost i j) = M.P i j * Real.exp x := by
    rw [PosMarkov.cost, sub_neg_eq_add, Real.exp_add, Real.exp_log hp, mul_comm]
  change M.P i j * (F j (Real.exp (x - M.cost i j)) / Real.exp (x - M.cost i j)) = _
  rw [hexp]
  field_simp [hp.ne', (Real.exp_pos x).ne']

private theorem normalized_dst_residual {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (x : ℝ) :
    F i (Real.exp x) / Real.exp x -
      renewalOp M (fun j y => F j (Real.exp y) / Real.exp y) i x =
        b i + (a i - deriv (F i) (Real.exp x)) / Real.exp x := by
  rw [renewalOp_normalized_dst, ← sub_div]
  field_simp [(Real.exp_pos x).ne']
  linarith only [hrec i (Real.exp x)]

private theorem baselineF_eq_above_ramp {s : ℕ} (M : PosMarkov s) (i : Fin s)
    {x : ℝ} (hx : 1 ≤ x) :
    baselineF M i x = x / M.entropyRate + M.fundCol i := by
  simp [baselineF, etaRamp_eq_one_of_one_le hx]

/-- The depth baseline has unit renewal residual once every transition stays
above the ramp. -/
theorem baselineF_residual_above_ramp {s : ℕ} (M : PosMarkov s) (i : Fin s)
    {x : ℝ} (hx : 1 ≤ x) (hshift : ∀ j, 1 ≤ x - M.cost i j) :
    baselineF M i x - renewalOp M (baselineF M) i x = 1 := by
  rw [baselineF_eq_above_ramp M i hx]
  unfold renewalOp
  simp_rw [fun j => baselineF_eq_above_ramp M j (hshift j), mul_add,
    Finset.sum_add_distrib]
  have hdepth : (∑ j, M.P i j * ((x - M.cost i j) / M.entropyRate)) =
      x / M.entropyRate - M.rowEntropy i / M.entropyRate := by
    calc
      _ = (∑ j, M.P i j * (x - M.cost i j)) / M.entropyRate := by
        rw [Finset.sum_div]
        simp only [mul_div_assoc]
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.row_sum, one_mul,
          PosMarkov.rowEntropy, sub_div]
  rw [hdepth]
  have hfund := M.fundCol_eq i
  unfold PosMarkov.mulVec at hfund
  linarith only [hfund]

/-- The depth reward on the right has the exact derivative expression used
in the exponential decay estimate. -/
theorem dstDepth_reward_above_ramp {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ)
    (hrec : ∀ i z, deriv (F i) z + F i z = 1 + z + ∑ j, F j (M.P i j * z))
    (i : Fin s) {x : ℝ} (hx : 1 ≤ x) (hshift : ∀ j, 1 ≤ x - M.cost i j) :
    rewardF M (fun j y => F j (Real.exp y) / Real.exp y) i x =
      (1 - deriv (F i) (Real.exp x)) / Real.exp x := by
  have hres := normalized_dst_residual M F (fun _ => 1) (fun _ => 1)
    (fun i z => by simpa only [one_mul] using hrec i z) i x
  have hbase := baselineF_residual_above_ramp M i hx hshift
  simp only [rewardF, renewalOp, mul_sub, Finset.sum_sub_distrib] at hres hbase ⊢
  linarith only [hres, hbase]

/-- The scalar mark reward on the right has the exact derivative expression
used in the exponential decay estimate. -/
theorem dstMark_reward_above_ramp {s : ℕ} (M : PosMarkov s)
    (G : Fin s → Fin s → ℝ → ℝ) (j : Fin s)
    (hrec : ∀ i z, deriv (G i j) z + G i j z =
      M.P i j + ∑ k, G k j (M.P i k * z))
    (i : Fin s) {x : ℝ} (hx : 1 ≤ x) (hshift : ∀ k, 1 ≤ x - M.cost i k) :
    rewardG M (fun i j y => G i j (Real.exp y) / Real.exp y) j i x =
      (M.P i j - deriv (G i j) (Real.exp x)) / Real.exp x := by
  have hres := normalized_dst_residual M (fun k => G k j) (fun k => M.P k j)
    (fun _ => 0) (fun i z => by simpa only [zero_mul, add_zero] using hrec i z) i x
  simp only [rewardG, renewalOp, baselineG_eq_zero_of_one_le M i j hx,
    fun k => baselineG_eq_zero_of_one_le M k j (hshift k), sub_zero, zero_add] at hres ⊢
  exact hres

end InfoTheory.PaperProofs.MarkovLz78Oscillations
