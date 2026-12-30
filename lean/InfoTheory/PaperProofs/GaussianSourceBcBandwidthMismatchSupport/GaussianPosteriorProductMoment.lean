import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! A likelihood envelope for arbitrary finite products of posterior moments. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

/-- The evidence times a product of normalized posterior moments is bounded
by one unnormalized moment of a common prior majorant. This bound avoids
negative powers of the evidence even when the product has many factors. -/
theorem gaussianObservation_weightedPosteriorProduct_le {A : Type*} [MeasurableSpace A]
    {d m : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {D : A → Fin d → ℝ} (hD : Measurable D)
    (hD₂ : Integrable (fun u => sqn (D u)) μ) (y : Fin d → ℝ)
    (f : Fin m → A → ℝ) (F : A → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hF : Integrable F μ)
    (hFm : Integrable (fun u => F u ^ m) μ)
    (hF₀ : ∀ u, 0 ≤ F u) (hBound : ∀ i u, |f i u| ≤ F u) :
    let p := gaussianObservationEvidence μ D 1 y
    let q := gaussianObservationPosterior μ D 1 y
    |p * ∏ i : Fin m, ∫ u, f i u ∂q| ≤ ∫ u, F u ^ m * gd 1 (y - D u) ∂μ := by
  intro p q
  have hp : 0 < p := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  letI : IsProbabilityMeasure q := gaussianObservationPosterior_isProbability μ hD hD₂ zero_lt_one y
  have hQ : Integrable F q := gaussianObservationPosterior_integrable μ hD hD₂ zero_lt_one hF y
  have hQm : Integrable (fun u => F u ^ m) q :=
    gaussianObservationPosterior_integrable μ hD hD₂ zero_lt_one hFm y
  have hJ : (∫ u, F u ∂q) ^ m ≤ ∫ u, F u ^ m ∂q :=
    (convexOn_pow m).map_integral_le
      ((continuous_id.pow m).continuousOn) isClosed_Ici (ae_of_all _ hF₀) hQ hQm
  have hfQ (i : Fin m) : |∫ u, f i u ∂q| ≤ ∫ u, F u ∂q :=
    abs_integral_le_integral_abs.trans (integral_mono
      (gaussianObservationPosterior_integrable μ hD hD₂ zero_lt_one (hf i) y).abs hQ (hBound i))
  have hProd : (∏ i : Fin m, |∫ u, f i u ∂q|) ≤ (∫ u, F u ∂q) ^ m := by
    calc
      _ ≤ ∏ _ : Fin m, ∫ u, F u ∂q :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hfQ i)
      _ = _ := by simp
  have hTilt : (∫ u, F u ^ m * gd 1 (y - D u) ∂μ) = p * ∫ u, F u ^ m ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one (fun u => F u ^ m) y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  rw [abs_mul, abs_of_pos hp, Finset.abs_prod, hTilt]
  exact mul_le_mul_of_nonneg_left (hProd.trans hJ) hp.le

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
