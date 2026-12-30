import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PredictionContraction

/-! Converting a squared maximal-correlation inequality into an energy contraction. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The maximal-correlation bound applied to the conditional mean gives its
squared-energy bound. -/
theorem prediction_energy_le_of_correlation {Ω W : Type*}
    [m₀ : MeasurableSpace Ω] [mW : MeasurableSpace W] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {w : Ω → W} {c : ℝ}
    (hw : Measurable w) (hX : MemLp X 2 μ) (hXZero : ∫ z, X z ∂μ = 0) (hc : 0 ≤ c)
    (hCorr : ∀ g : W → ℝ, Measurable g → MemLp (g ∘ w) 2 μ →
      (∫ z, (g ∘ w) z ∂μ) = 0 →
      (∫ z, X z * (g ∘ w) z ∂μ) ^ 2 ≤
        c * (∫ z, X z ^ 2 ∂μ) * (∫ z, (g ∘ w) z ^ 2 ∂μ)) :
    (∫ z, μ[X | mW.comap w] z ^ 2 ∂μ) ≤ c * ∫ z, X z ^ 2 ∂μ := by
  let m := mW.comap w
  let G := μ[X | m]
  have hG : MemLp G 2 μ := hX.condExp one_le_two
  have hObs : StronglyMeasurable[m] G := stronglyMeasurable_condExp
  obtain ⟨g, hg, hEq⟩ := hObs.exists_eq_measurable_comp
  have hgLp : MemLp (g ∘ w) 2 μ := by rw [← hEq]; exact hG
  have hGZero : ∫ z, G z ∂μ = 0 := by
    change (∫ z, μ[X | m] z ∂μ) = 0
    rw [integral_condExp hw.comap_le, hXZero]
  have hgZero : ∫ z, (g ∘ w) z ∂μ = 0 := by rw [← hEq]; exact hGZero
  have hOrth := integral_predictionResidual_mul (μ := μ) hw.comap_le hX hG hObs
  change (∫ z, ((X - G) * G) z ∂μ) = 0 at hOrth
  have hXG : Integrable (X * G) μ := memLp_one_iff_integrable.mp (hX.mul hG)
  have hGG : Integrable (G * G) μ := memLp_one_iff_integrable.mp (hG.mul hG)
  rw [sub_mul, integral_sub' hXG hGG, sub_eq_zero] at hOrth
  have hCross : (∫ z, X z * G z ∂μ) = ∫ z, G z ^ 2 ∂μ := by
    simpa only [Pi.mul_apply, pow_two] using hOrth
  have h := hCorr g hg.measurable hgLp hgZero
  rw [← hEq, hCross, pow_two] at h
  change (∫ z, G z ^ 2 ∂μ) ≤ _
  have hNonneg : 0 ≤ ∫ z, G z ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hNonneg with hZero | hPos
  · rw [← hZero]
    exact mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _)
  · exact le_of_mul_le_mul_right h hPos

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
