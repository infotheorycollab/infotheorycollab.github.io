import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalLikelihoodDerivative

/-! Differentiation of the Gaussian output entropy integrand at a fixed observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

/-- The derivative of the evidence times its logarithm. Differentiation of
the observation integral additionally needs the likelihood and log bounds. -/
theorem hasDerivAt_diagonalGaussianEvidence_mul_log {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ i : Fin d, Integrable (fun u : Fin d → ℝ => |u i|) μ)
    (γ y : Fin d → ℝ) (i : Fin d) (hγ : 0 < γ i)
    (hMoment : Integrable (fun u => sqn (diagonalGaussianDrift γ u)) μ) :
    let p (r : ℝ) := gaussianObservationEvidence μ (diagonalGaussianDrift (Function.update γ i r)) 1 y
    let p' := ∫ u, diagonalGaussianScore γ y u i * gd 1 (y - diagonalGaussianDrift γ u) ∂μ
    HasDerivAt (fun r => p r * Real.log (p r)) (p' * (1 + Real.log (p (γ i)))) (γ i) := by
  intro p p'
  have hPos : 0 < p (γ i) := by
    simpa [p] using gaussianObservationEvidence_pos μ
      (diagonalGaussianDrift_measurable γ) hMoment zero_lt_one y
  have hP : HasDerivAt p p' (γ i) := by
    simpa only [p, p', gaussianObservationEvidence, one_mul] using
      hasDerivAt_diagonalGaussian_weightedIntegral (μ := μ) (f := fun _ => 1) (integrable_const _)
        (fun j => by simpa using hCoord j) γ y i hγ
  have hLog := (Real.hasDerivAt_log hPos.ne').comp (γ i) hP
  have h := hP.mul hLog
  change HasDerivAt (fun r => p r * Real.log (p r)) _ (γ i) at h
  convert h using 1
  simp only [Function.comp_apply]
  field_simp [hPos.ne']
  <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
