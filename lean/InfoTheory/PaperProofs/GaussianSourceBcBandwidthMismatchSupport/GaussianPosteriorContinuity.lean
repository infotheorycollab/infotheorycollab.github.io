import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of Gaussian likelihood moments in the channel gains. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos gd_le pk sqn continuous_gd)

/-- The unnormalized moment of any prior-integrable test is continuous in the
drift parameter if the drift is pointwise continuous. Gaussian likelihood is
uniformly bounded in the drift, including when a channel gain vanishes. -/
theorem continuous_gaussianObservation_weightedIntegral {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [FirstCountableTopology E] {n : ℕ}
    {μ : Measure A} {drift : E → A → Fin n → ℝ}
    (hDriftM : ∀ a, Measurable (drift a)) (hDriftC : ∀ x, Continuous (fun a => drift a x))
    {N : ℝ} (hN : 0 < N) {f : A → ℝ} (hf : Integrable f μ) (y : Fin n → ℝ) :
    Continuous (fun a => ∫ x, f x * gd N (y - drift a x) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x => Real.exp (pk n N) * ‖f x‖)
    (Eventually.of_forall fun a' => hf.aestronglyMeasurable.mul
      (((continuous_gd (n := n) N).measurable.comp (measurable_const.sub (hDriftM a'))).aestronglyMeasurable))
    (Eventually.of_forall fun a' => ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_of_nonneg (gd_pos hN _).le, mul_comm (Real.exp (pk n N))]
      exact mul_le_mul_of_nonneg_left (gd_le hN _) (norm_nonneg _))
    (hf.norm.const_mul _)
    (ae_of_all _ fun x => ((continuous_const : Continuous (fun _ : E => f x)).mul
      ((continuous_gd (n := n) N).comp (continuous_const.sub (hDriftC x)))).continuousAt)

/-- Consequently, the normalized likelihood moments are continuous even
where a channel gain vanishes, as long as the noise variance stays positive. -/
theorem continuous_gaussianObservation_normalizedMoment {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [FirstCountableTopology E] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : E → A → Fin n → ℝ}
    (hDriftM : ∀ a, Measurable (drift a)) (hDriftC : ∀ x, Continuous (fun a => drift a x))
    (hMoment : ∀ a, Integrable (fun x => sqn (drift a x)) μ)
    {N : ℝ} (hN : 0 < N) {f : A → ℝ} (hf : Integrable f μ) (y : Fin n → ℝ) :
    Continuous (fun a => (∫ x, f x * gd N (y - drift a x) ∂μ) /
      gaussianObservationEvidence μ (drift a) N y) := by
  have hEvidence : Continuous (fun a => gaussianObservationEvidence μ (drift a) N y) := by
    simpa only [one_mul, gaussianObservationEvidence] using
      continuous_gaussianObservation_weightedIntegral hDriftM hDriftC hN
        (integrable_const (1 : ℝ)) y
  exact (continuous_gaussianObservation_weightedIntegral hDriftM hDriftC hN hf y).div
    hEvidence (fun a => (gaussianObservationEvidence_pos μ (hDriftM a) (hMoment a) hN y).ne')


/-- The likelihood-weighted moment and the normalized posterior expectation
are the same quantity after division by the evidence. -/
theorem gaussianObservationPosterior_integral_eq_ratio {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) (f : A → ℝ) (y : Fin n → ℝ) :
    ∫ x, f x ∂gaussianObservationPosterior μ drift N y =
      (∫ x, f x * gd N (y - drift x) ∂μ) / gaussianObservationEvidence μ drift N y := by
  let p := gaussianObservationEvidence μ drift N y
  have hp := gaussianObservationEvidence_pos μ hDrift hMoment hN y
  have hL : Measurable (fun x => gd N (y - drift x)) :=
    (continuous_gd (n := n) N).measurable.comp (measurable_const.sub hDrift)
  have hd : Measurable (fun x => ENNReal.ofReal (gd N (y - drift x) / p)) :=
    (hL.div_const p).ennreal_ofReal
  change (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (gd N (y - drift x) / p))) =
    (∫ x, f x * gd N (y - drift x) ∂μ) / p
  rw [integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hReal (x : A) : (ENNReal.ofReal (gd N (y - drift x) / p)).toReal =
      gd N (y - drift x) / p :=
    ENNReal.toReal_ofReal (div_nonneg (gd_pos hN _).le hp.le)
  simp_rw [hReal, smul_eq_mul]
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
