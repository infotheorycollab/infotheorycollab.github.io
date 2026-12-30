import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPureNecessary
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarBranchConcentration
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPurityFractions

/-! The early pure fractions are controlled by their necessary branch counts. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Before the necessary good purification depth, a large-deviation plus
    count is needed for any Rate-1 prefix. -/
theorem mixtureRateOne_early_fraction_le {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    {f d : ℝ} (hf : 1 ≤ f) (hd : 0 < d)
    (hZ : mixtureOverlap μ ∈ Set.Ioo (0 : ℝ) 1)
    (hDepth : (2 : ℝ) ^ ((s : ℝ) / 2 + d) * (-Real.log (mixtureOverlap μ)) ≤
      f * Real.log 2 + (t : ℝ) * Real.log (5 / 4)) :
    purePrefixFraction (s := s) (t := t) (mixtureThresholdInformation μ f) ≤
      (s : ℝ) / (4 * d ^ 2) := by
  rw [purePrefixFraction_eq_event]
  refine (wordEventFraction_mono (larger := fun w : Word s =>
    (s : ℝ) / 2 + d ≤ ((List.ofFn w).count true : ℝ)) ?_).trans
      (wordEventFraction_branch_above true s hd)
  intro w hw
  by_contra! hCount
  have hPower : ((2 ^ (List.ofFn w).count true : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / 2 + d) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hCount.le
  have hLog : 0 ≤ -Real.log (mixtureOverlap μ) := neg_nonneg.mpr (Real.log_nonpos hZ.1.le hZ.2.le)
  have h := mixtureRateOne_prefix_weight_necessary μ hf hZ.1 w hw
  have hUpper := (mul_le_mul_of_nonneg_right hPower hLog).trans hDepth
  exact not_lt_of_ge hUpper h

/-- Before the necessary bad purification depth, a large-deviation minus
    count is needed for any Rate-0 prefix. -/
theorem mixtureRateZero_early_fraction_le {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    {f d : ℝ} (hf : 1 ≤ f) (hd : 0 < d)
    (hZ : mixtureOverlap μ ∈ Set.Ioo (0 : ℝ) 1)
    (hDepth : (2 : ℝ) ^ ((s : ℝ) / 2 + d) * (-Real.log (1 - mixtureOverlap μ)) ≤
      (t : ℝ) * Real.log 2 - Real.log f - Real.log (Real.log 2)) :
    purePrefixFraction (s := s) (t := t) (fun w => ¬mixtureThresholdInformation μ f w) ≤
      (s : ℝ) / (4 * d ^ 2) := by
  rw [purePrefixFraction_eq_event]
  refine (wordEventFraction_mono (larger := fun w : Word s =>
    (s : ℝ) / 2 + d ≤ ((List.ofFn w).count false : ℝ)) ?_).trans
      (wordEventFraction_branch_above false s hd)
  intro w hw
  by_contra! hCount
  have hPower : ((2 ^ (List.ofFn w).count false : ℕ) : ℝ) < (2 : ℝ) ^ ((s : ℝ) / 2 + d) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hCount
  have hLog : 0 < -Real.log (1 - mixtureOverlap μ) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hZ.2) (by linarith only [hZ.1]))
  have h := mixtureRateZero_prefix_weight_necessary μ (zero_lt_one.trans_le hf) hZ.2 w hw
  have hUpper := (mul_lt_mul_of_pos_right hPower hLog).trans_le hDepth
  exact not_le_of_gt hUpper h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
