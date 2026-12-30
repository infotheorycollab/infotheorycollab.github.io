import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedReliability

/-! The block-error estimate for the unmodified threshold code. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem truncatedInformation_zero_suffix {m : ℕ} (p : Word m → Prop) :
    truncatedInformation (s := m) (t := 0) p = p := by
  funext w
  apply propext
  refine ⟨truncatedInformation_subset,?_⟩
  intro hw v
  have hv : v = ((joinWords m 0).symm w).2 := Subsingleton.elim _ _
  rw [hv]
  exact ((joinWords m 0).apply_symm_apply w).symm ▸ hw

/-- Applying the same channel-decoder estimate with no frozen suffix depth
    gives the printed bound for the original, unmodified threshold code. -/
theorem polarThreshold_uniformBlockError_le {m : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ) :
    let c := PrunedCircuit.compile m (mixtureThresholdInformation μ f)
    uniformBmsBlockError μ c c ≤ Real.exp (((m : ℝ) - f) * Real.log 2) ∧
      uniformBmsBlockError μ c (becExpandedSC c) ≤ Real.exp (((m : ℝ) - f) * Real.log 2) := by
  simpa only [truncatedInformation_zero_suffix, Nat.add_zero] using
    truncatedPrefix_uniformBlockError_le (s := m) (t := 0) μ f

/-- Substituting a threshold shifted by m attains the requested exponent
    directly, with the same code and decoder used by the general bound. -/
theorem polarThreshold_uniformBlockError_shifted_le {m : ℕ} (μ : ProbabilityMeasure OverlapLabel) (g : ℝ) :
    let c := PrunedCircuit.compile m (mixtureThresholdInformation μ ((m : ℝ) + g))
    uniformBmsBlockError μ c c ≤ Real.exp (-g * Real.log 2) ∧
      uniformBmsBlockError μ c (becExpandedSC c) ≤ Real.exp (-g * Real.log 2) := by
  have he : (m : ℝ) - ((m : ℝ) + g) = -g := by ring
  simpa only [he] using polarThreshold_uniformBlockError_le (m := m) μ ((m : ℝ) + g)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
