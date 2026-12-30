import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CitedHybridCoding
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridSchemePowers
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalEnergy

/-! The coded Gaussian variables coincide with the physical scalar channel. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters

private theorem design_eq (q₁ q₂ g₁ g₂ : ℝ) :
    hybridDesign q₁ q₂ g₁ g₂ =
      let h := (Real.sqrt (2 : ℝ))⁻¹
      !![Real.sqrt q₁ * h, Real.sqrt q₁ * h; Real.sqrt q₂ * h, -Real.sqrt q₂ * h;
         (g₁ + g₂) * h, (g₁ - g₂) * h] := rfl

private theorem receivedRows_eq (s : GaussianHybridParameters) (ρ : ℝ) :
    hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1) =
      !![1, 0, 0; 0, 1, 0; s.digital 0, s.digital 1, 1] *
        hybridObservationRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) := rfl

theorem aux_eq (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) (z : HybridSample) :
    s.aux ρ i z = Real.sqrt (s.q i) * source ρ z i + z (![2, 3] i) := by
  fin_cases i <;>
    simp [aux, receiver, source, receivedRows_eq, hybridObservationRows, design_eq,
      hybridNoiseRows, hybridModeRows, modeRotation, gaussianReadouts_eq_mulVec,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem output_eq (s : GaussianHybridParameters) (ρ : ℝ) (z : HybridSample) :
    s.output ρ z = s.input ρ 0 z + s.input ρ 1 z + z 4 := by
  simp [output, input, aux_eq, receiver, source, receivedRows_eq, hybridObservationRows, design_eq,
    hybridNoiseRows, hybridModeRows, modeRotation, gaussianReadouts_eq_mulVec,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem distortion_le_one (s : GaussianHybridParameters) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (i : Fin 2) : s.distortion ρ i ≤ 1 := by
  have hSq : ∫ z, (source ρ z i) ^ 2 ∂stdGaussian HybridSample = 1 := by
    have h := hybrid_input_power ρ 1 0 0 hρ hρ₁ i
    fin_cases i <;> simpa [source] using h
  have hLp := ((gaussianReadouts_gaussian (modeRotation * hybridModeRows ρ)).eval i).memLp_two
  have h := integral_predictionResidual_sq_le (gaussianReadouts_measurable
      (hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
        (s.digital 0) (s.digital 1))).comap_le hLp
      (memLp_const (0 : ℝ)) stronglyMeasurable_const
  rw [← hSq]
  simpa only [distortion, receiver, source, sub_zero] using h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters
