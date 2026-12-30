import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalLikelihoodDerivative

/-! Pointwise SNR derivative of the evidence-weighted posterior mean square. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

def diagonalGaussianWeightedMeanSquare {d : ℕ} (μ : Measure (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (γ y : Fin d → ℝ) : ℝ :=
  (∫ u, f u * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) ^ 2 /
    gaussianObservationEvidence μ (diagonalGaussianDrift γ) 1 y

/-- Differentiating the evidence-weighted mean square produces a score term
expressed using the normalized posterior at the same observation. -/
theorem hasDerivAt_diagonalGaussianWeightedMeanSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f μ)
    (hCoord : ∀ i : Fin d, Integrable (fun u : Fin d → ℝ => |u i|) μ)
    (hWeighted : ∀ i, Integrable (fun u => ‖f u‖ * |u i|) μ)
    (γ y : Fin d → ℝ) (i : Fin d) (hγ : 0 < γ i)
    (hMoment : Integrable (fun u => sqn (diagonalGaussianDrift γ u)) μ) :
    let p := gaussianObservationEvidence μ (diagonalGaussianDrift γ) 1 y
    let q := gaussianObservationPosterior μ (diagonalGaussianDrift γ) 1 y
    let m := ∫ u, f u ∂q
    let score (u : Fin d → ℝ) := diagonalGaussianScore γ y u i
    HasDerivAt (fun r => diagonalGaussianWeightedMeanSquare μ f (Function.update γ i r) y)
      (p * (2 * m * (∫ u, f u * score u ∂q) - m ^ 2 * ∫ u, score u ∂q)) (γ i) := by
  intro p q m score
  let K (r : ℝ) (u : Fin d → ℝ) := gd 1 (y - diagonalGaussianDrift (Function.update γ i r) u)
  let P (r : ℝ) := ∫ u, K r u ∂μ
  let M (r : ℝ) := ∫ u, f u * K r u ∂μ
  let a := ∫ u, f u * score u ∂q
  let b := ∫ u, score u ∂q
  have hp : 0 < p := gaussianObservationEvidence_pos μ (diagonalGaussianDrift_measurable γ)
    hMoment zero_lt_one y
  have hTilt (g : (Fin d → ℝ) → ℝ) :
      (∫ u, g u * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) = p * ∫ u, g u ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ (diagonalGaussianDrift_measurable γ)
      hMoment zero_lt_one g y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hP₀ : P (γ i) = p := by simp [P, K, p, gaussianObservationEvidence]
  have hM₀ : M (γ i) = p * m := by simpa [M, K, m] using hTilt f
  have hP : HasDerivAt P (p * b) (γ i) := by
    have h := hasDerivAt_diagonalGaussian_weightedIntegral (μ := μ) (f := fun _ => 1)
      (integrable_const _) (fun j => by simpa using hCoord j) γ y i hγ
    simp only [one_mul] at h
    change HasDerivAt P (∫ u, score u * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) (γ i) at h
    rw [hTilt score] at h
    exact h
  have hM : HasDerivAt M (p * a) (γ i) := by
    have h := hasDerivAt_diagonalGaussian_weightedIntegral hf hWeighted γ y i hγ
    simp only [← mul_assoc] at h
    change HasDerivAt M (∫ u, (f u * score u) * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) (γ i) at h
    rw [hTilt (fun u => f u * score u)] at h
    exact h
  have hResult := (hM.pow 2).div hP (show P (γ i) ≠ 0 by rw [hP₀]; exact hp.ne')
  change HasDerivAt (M ^ 2 / P) (((2 : ℝ) * (M (γ i)) ^ (2 - 1 : ℕ) * (p * a) * P (γ i) -
    (M (γ i)) ^ 2 * (p * b)) / (P (γ i)) ^ 2) (γ i) at hResult
  rw [hM₀, hP₀] at hResult
  have hEq : ((2 : ℝ) * (p * m) ^ (2 - 1 : ℕ) * (p * a) * p -
      (p * m) ^ 2 * (p * b)) / p ^ 2 = p * (2 * m * a - m ^ 2 * b) := by
    field_simp [hp.ne']
    <;> ring
  rw [hEq] at hResult
  exact hResult

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
