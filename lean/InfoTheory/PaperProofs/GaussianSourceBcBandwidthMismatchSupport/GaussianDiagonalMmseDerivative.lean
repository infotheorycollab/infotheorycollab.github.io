import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskFluxIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCoordinateIntegral
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskIdentity

/-! The diagonal-channel MMSE derivative in an individual positive SNR coordinate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

/-- Differentiating the average posterior mean square in gain i gives the
expected squared posterior covariance between coordinates j and i. -/
theorem hasDerivAt_diagonalGaussian_averagedMeanSquare_covarianceSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ l : Fin d, MemLp (fun u : Fin d → ℝ => u l) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i j : Fin d) (hi : 0 < γ i) :
    HasDerivAt
      (fun r => ∫ y, diagonalGaussianWeightedMeanSquare μ (fun u => u j) (Function.update γ i r) y)
      (∫ y, diagonalGaussianWeightedCovarianceSquare μ (fun u => u j) γ y i) (γ i) := by
  let f (u : Fin d → ℝ) := u j
  let F (r : ℝ) := diagonalGaussianWeightedMeanSquare μ f (Function.update γ i r)
  let target (y : Fin d → ℝ) := diagonalGaussianWeightedCovarianceSquare μ f γ y i
  let direct (y : Fin d → ℝ) := diagonalGaussianWeightedMeanSquare_score μ γ y i j
  let flux (y : Fin d → ℝ) := diagonalGaussianRiskFlux μ f γ y i
  have hfm : Measurable f := measurable_pi_apply j
  have hPrior₄ (l : Fin d) : Integrable (fun u : Fin d → ℝ => (u l ^ 2) ^ 2) μ := by
    simpa only [← pow_two] using diagonalGaussian_prior_coordinate_prod_sq_integrable ha hExp l l
  obtain ⟨hFlux, hTarget⟩ := diagonalGaussianRiskFlux_and_covarianceSquare_integrable μ
    hfm (hPrior j).integrable_sq (hPrior₄ j) γ i hPrior (hPrior₄ i)
    (diagonalGaussian_prior_coordinate_prod_sq_integrable ha hExp j i)
  obtain ⟨hDirect, hRaw⟩ := hasDerivAt_diagonalGaussian_averagedMeanSquare_score μ hPrior ha hExp γ i j hi
  have hFactor : 2 * sqrt (γ i) ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.mpr hi).ne'
  refine hasDerivAt_integral_eq_of_coordinateFlux i hFactor hDirect hTarget hFlux hRaw (fun y => ?_)
  have h := hasDerivAt_diagonalGaussianRiskFlux μ hfm (hPrior j) hPrior γ y i hi
  simpa only [f, direct, target, flux, diagonalGaussianWeightedCovarianceSquare,
    diagonalGaussianWeightedMeanSquare_score, ← mul_sub, mul_assoc] using h

/-- On the diagonal likelihood experiment, the expected conditional variance
loses exactly the expected covariance square when the SNR coordinate grows. -/
theorem hasDerivAt_diagonalGaussian_expectedVariance_covarianceSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ l : Fin d, MemLp (fun u : Fin d → ℝ => u l) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i j : Fin d) (hi : 0 < γ i) :
    HasDerivAt
      (fun r =>
        let J := gaussianObservationJoint μ (diagonalGaussianDrift (Function.update γ i r)) 1
        let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
        ∫ p, (J[(fun p => (p.1 j) ^ 2) | H] p - (J[(fun p => p.1 j) | H] p) ^ 2) ∂J)
      (-(∫ y, diagonalGaussianWeightedCovarianceSquare μ (fun u => u j) γ y i)) (γ i) := by
  have hD₂ (γ₀ : Fin d → ℝ) : Integrable (fun u => sqn (diagonalGaussianDrift γ₀ u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun l _ => ((hPrior l).const_smul (sqrt (γ₀ l))).integrable_sq
  have hMean := hasDerivAt_diagonalGaussian_averagedMeanSquare_covarianceSquare μ hPrior ha hExp γ i j hi
  have h := (hasDerivAt_const (γ i) (c := ∫ u, (u j) ^ 2 ∂μ)).sub hMean
  simp only [zero_sub] at h
  convert h using 1
  funext r
  have hRisk := gaussianObservation_expectedVariance_eq_weightedMoments μ
    (diagonalGaussianDrift_measurable (Function.update γ i r)) (hD₂ _) zero_lt_one
    (measurable_pi_apply j) (hPrior j)
  exact hRisk

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
