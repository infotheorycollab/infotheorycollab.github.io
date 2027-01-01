import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzGridLaw
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridLimitLaw

/-! Finite sums equal their actual Gaussian-grid expectations. -/

noncomputable section

open MeasureTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The finite source and side-observation moment is the moment of their
quantizers on the original law. -/
theorem gaussianWzMeasuredPrior_integral {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X × Y) (hf : Measurable f) (c : X × Y → ℝ) :
    (∫ ω, c (f ω) ∂μ) = ∑ xy, (gaussianWzMeasuredPrior μ f hf).pmf xy * c xy := by
  rw [← integral_map hf.aemeasurable (measurable_of_finite c).aestronglyMeasurable]
  have hLaw : toMeasure (gaussianWzMeasuredPrior μ f hf) = μ.map f :=
    cascade_toMeasure_finiteLaw _
  rw [← hLaw, cascade_integral_toMeasure_fintype]

/-- A finite Wyner--Ziv test-channel distortion is the same expectation
under the actual Gaussian-noise augmentation. -/
theorem gaussianWzMeasuredPrior_quantized_gaussian_expectation {Ω X Y U : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype U]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X × Y) (hf : Measurable f) (m : X → ℝ)
    (q : ℝ → U) (hq : Measurable q) (v : ℝ≥0) (c : X × U × Y → ℝ) :
    (∫ z, c ((f z.1).1, q (m (f z.1).1 + z.2), (f z.1).2) ∂(μ.prod (ProbabilityTheory.gaussianReal 0 v))) =
      ∑ x : X, ∑ y : Y, ∑ u : U,
        (gaussianWzMeasuredPrior μ f hf).pmf (x, y) *
          (cascadeGaussianQuantizedOutput q hq (m x) v).pmf u * c (x, u, y) := by
  let F (z : Ω × ℝ) := ((f z.1).1, q (m (f z.1).1 + z.2), (f z.1).2)
  have hm : Measurable m := measurable_of_finite _
  have hF : Measurable F := by unfold F; fun_prop
  change (∫ z, c (F z) ∂(μ.prod (ProbabilityTheory.gaussianReal 0 v))) = _
  rw [← integral_map hF.aemeasurable (measurable_of_finite c).aestronglyMeasurable]
  change (∫ z, c z ∂((μ.prod (ProbabilityTheory.gaussianReal 0 v)).map _)) = _
  rw [gaussianWzMeasuredPrior_quantized_gaussian_law μ f hf m q hq v, cascade_integral_toMeasure_fintype,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
