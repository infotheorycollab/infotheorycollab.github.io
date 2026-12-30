import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDerivativeBound

/-! A prior-weighted domination of the posterior score expression. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

/-- The likelihood-weighted posterior score for the mean square is bounded
by likelihood-weighted prior moments. The bound contains no inverse evidence. -/
theorem gaussianObservation_posteriorMeanSquare_score_le_weightedMoments
    {A : Type*} [MeasurableSpace A] {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {drift : A → Fin n → ℝ} (hDrift : Measurable drift)
    (hMoment : Integrable (fun x => sqn (drift x)) μ) (y : Fin n → ℝ)
    {f g : A → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hf₄ : Integrable (fun x => (f x ^ 2) ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    (hfg₂ : Integrable (fun x => (f x * g x) ^ 2) μ) :
    let p := gaussianObservationEvidence μ drift 1 y
    let q := gaussianObservationPosterior μ drift 1 y
    let ℓ (x : A) := gd 1 (y - drift x)
    |p * (2 * (∫ x, f x ∂q) * (∫ x, f x * g x ∂q) -
      (∫ x, f x ∂q) ^ 2 * (∫ x, g x ∂q))| ≤
      (∫ x, f x ^ 2 * ℓ x ∂μ) + (∫ x, (f x * g x) ^ 2 * ℓ x ∂μ) +
      ((∫ x, (f x ^ 2) ^ 2 * ℓ x ∂μ) + (∫ x, g x ^ 2 * ℓ x ∂μ)) / 2 := by
  intro p q ℓ
  letI : IsProbabilityMeasure q :=
    gaussianObservationPosterior_isProbability μ hDrift hMoment zero_lt_one y
  have hp : 0 < p := gaussianObservationEvidence_pos μ hDrift hMoment zero_lt_one y
  have hLp {u : A → ℝ} (hum : Measurable u) (hu : Integrable (fun x => u x ^ 2) μ) :
      MemLp u 2 q :=
    (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr
      (gaussianObservationPosterior_integrable μ hDrift hMoment zero_lt_one hu y)
  have hBound := posteriorMeanSquare_score_abs_le (hLp hfm hf₂) (hLp (hfm.pow_const 2) hf₄)
    (hLp hgm hg₂) (hLp (hfm.mul hgm) hfg₂)
  have hTilt (u : A → ℝ) : (∫ x, u x * ℓ x ∂μ) = p * ∫ x, u x ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment zero_lt_one u y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  rw [abs_mul, abs_of_pos hp, hTilt, hTilt, hTilt, hTilt]
  linarith only [mul_le_mul_of_nonneg_left hBound hp.le]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
