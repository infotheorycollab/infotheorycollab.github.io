import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodEnvelope
import Mathlib.Probability.Moments.Variance

/-! Dominated continuity of the mean-square risk of Gaussian posteriors. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos gd_le continuous_gd pk sqn)

/-- A Gaussian observation posterior preserves integrable test functions. -/
theorem gaussianObservationPosterior_integrable {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) {f : A → ℝ} (hf : Integrable f μ) (y : Fin n → ℝ) :
    Integrable f (gaussianObservationPosterior μ drift N y) := by
  let p := gaussianObservationEvidence μ drift N y
  have hp := gaussianObservationEvidence_pos μ hDrift hMoment hN y
  have hL : Measurable (fun x => gd N (y - drift x) / p) :=
    ((continuous_gd (n := n) N).measurable.comp (measurable_const.sub hDrift)).div_const _
  change Integrable f (μ.withDensity (fun x => ENNReal.ofReal (gd N (y - drift x) / p)))
  rw [integrable_withDensity_iff hL.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hReal (x : A) :
      (ENNReal.ofReal (gd N (y - drift x) / p)).toReal = gd N (y - drift x) / p :=
    ENNReal.toReal_ofReal (div_nonneg (gd_pos hN _).le hp.le)
  simp only [hReal]
  refine (hf.norm.const_mul (Real.exp (pk n N) / p)).mono'
    (hf.aestronglyMeasurable.mul hL.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (gd_pos hN _).le hp.le)]
  calc
    _ ≤ ‖f x‖ * (Real.exp (pk n N) / p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (gd_le hN _) hp.le) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The likelihood-weighted posterior mean square is bounded by the prior
average of the likelihood-weighted square. -/
theorem gaussianObservation_mean_square_le_weighted_second {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) {f : A → ℝ} (hf : Measurable f)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (y : Fin n → ℝ) :
    (∫ x, f x * gd N (y - drift x) ∂μ) ^ 2 / gaussianObservationEvidence μ drift N y ≤
      ∫ x, f x ^ 2 * gd N (y - drift x) ∂μ := by
  let q := gaussianObservationPosterior μ drift N y
  let p := gaussianObservationEvidence μ drift N y
  have hp : 0 < p := gaussianObservationEvidence_pos μ hDrift hMoment hN y
  haveI : IsProbabilityMeasure q := gaussianObservationPosterior_isProbability μ hDrift hMoment hN y
  have hInt : Integrable (fun x => f x ^ 2) q :=
    gaussianObservationPosterior_integrable μ hDrift hMoment hN hf₂ y
  have hLp : MemLp f 2 q := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hInt
  let a := ∫ x, f x ^ 2 * gd N (y - drift x) ∂μ
  let b := ∫ x, f x * gd N (y - drift x) ∂μ
  have hFirst : (∫ x, f x ∂q) = b / p :=
    gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment hN f y
  have hSecond : (∫ x, f x ^ 2 ∂q) = a / p :=
    gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment hN (fun x => f x ^ 2) y
  have hVar : 0 ≤ (∫ x, f x ^ 2 ∂q) - (∫ x, f x ∂q) ^ 2 := by
    have h := variance_nonneg (X := f) (μ := q)
    rw [variance_eq_sub hLp] at h
    exact h
  rw [hFirst, hSecond] at hVar
  have h := mul_nonneg hp.le hVar
  have hAlgebra : p * (a / p - (b / p) ^ 2) = a - b ^ 2 / p := by
    field_simp [hp.ne']
  rw [hAlgebra] at h
  exact sub_nonneg.mp h

/-- If the quadratic drift has an integrable exponential envelope for the
test's second moment, the average square of the posterior mean varies
continuously with the channel drift. -/
theorem continuous_gaussianObservation_meanSquareIntegral {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [FirstCountableTopology E] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : E → A → Fin n → ℝ}
    (hDriftM : ∀ a, Measurable (drift a)) (hDriftC : ∀ x, Continuous (fun a => drift a x))
    (hMoment : ∀ a, Integrable (fun x => sqn (drift a x)) μ)
    {f envelope : A → ℝ} (hf : Measurable f) (hf₁ : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hDriftBound : ∀ a, ∀ᵐ x ∂μ, sqn (drift a x) ≤ envelope x)
    (hEnv : Integrable (fun x => f x ^ 2 * Real.exp ((ε / (2 * (1 - ε))) * envelope x)) μ) :
    Continuous (fun a => ∫ y : Fin n → ℝ,
      (∫ x, f x * gd 1 (y - drift a x) ∂μ) ^ 2 / gaussianObservationEvidence μ (drift a) 1 y) := by
  let t := ε / (2 * (1 - ε))
  let I := ∫ x, f x ^ 2 * Real.exp (t * envelope x) ∂μ
  let C := Real.exp (pk n 1)
  let F (a : E) (y : Fin n → ℝ) :=
    (∫ x, f x * gd 1 (y - drift a x) ∂μ) ^ 2 / gaussianObservationEvidence μ (drift a) 1 y
  have ht : 0 ≤ t := div_nonneg hε.le (by linarith)
  have hFmeas (a : E) : Measurable (F a) := by
    have hL : Measurable (fun p : (Fin n → ℝ) × A => gd 1 (p.1 - drift a p.2)) :=
      (continuous_gd (n := n) 1).measurable.comp
        (measurable_fst.sub ((hDriftM a).comp measurable_snd))
    have hPair : StronglyMeasurable (Function.uncurry (fun y x => f x * gd 1 (y - drift a x))) :=
      ((hf.comp measurable_snd).mul hL).stronglyMeasurable
    have hNum : Measurable (fun y => ∫ x, f x * gd 1 (y - drift a x) ∂μ) :=
      hPair.integral_prod_right.measurable
    exact (hNum.pow_const 2).div (gaussianObservationEvidence_measurable μ (hDriftM a) 1)
  have hFcont (y : Fin n → ℝ) : Continuous (fun a => F a y) := by
    have hNum := continuous_gaussianObservation_weightedIntegral hDriftM hDriftC zero_lt_one hf₁ y
    have hDen : Continuous (fun a => gaussianObservationEvidence μ (drift a) 1 y) := by
      simpa only [gaussianObservationEvidence, one_mul] using
        continuous_gaussianObservation_weightedIntegral hDriftM hDriftC zero_lt_one
          (integrable_const (1 : ℝ)) y
    exact (hNum.pow 2).div hDen
      (fun a => (gaussianObservationEvidence_pos μ (hDriftM a) (hMoment a) zero_lt_one y).ne')
  have hFbound (a : E) (y : Fin n → ℝ) : ‖F a y‖ ≤ (C * I) * Real.exp (-(ε / 2) * sqn y) := by
    let V := C * Real.exp (-(ε / 2) * sqn y)
    have hV : 0 ≤ V := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hp := gaussianObservationEvidence_pos μ (hDriftM a) (hMoment a) zero_lt_one y
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
    refine (gaussianObservation_mean_square_le_weighted_second μ (hDriftM a) (hMoment a)
      zero_lt_one hf hf₂ y).trans ?_
    have hL : Measurable (fun x => gd 1 (y - drift a x)) :=
      (continuous_gd (n := n) 1).measurable.comp (measurable_const.sub (hDriftM a))
    have hSquareInt : Integrable (fun x => f x ^ 2 * gd 1 (y - drift a x)) μ := by
      refine (hf₂.const_mul C).mono' ((hf.pow_const 2).mul hL).aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gd_pos zero_lt_one _).le), mul_comm C]
        exact mul_le_mul_of_nonneg_left (gd_le zero_lt_one _) (sq_nonneg _)
    have hD := integral_mono_ae hSquareInt (hEnv.const_mul V) ((hDriftBound a).mono fun x hx => by
      have hL := gaussianLikelihood_le_exp_envelope hε.le hε₁ y (drift a x)
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)
      calc
        f x ^ 2 * gd 1 (y - drift a x) ≤ f x ^ 2 * (V * Real.exp (t * sqn (drift a x))) :=
          mul_le_mul_of_nonneg_left hL (sq_nonneg _)
        _ ≤ f x ^ 2 * (V * Real.exp (t * envelope x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hV) (sq_nonneg _)
        _ = _ := by ring)
    rw [integral_const_mul] at hD
    exact hD.trans_eq (by dsimp only [V, I]; ring)
  rw [continuous_iff_continuousAt]
  intro a
  exact tendsto_integral_filter_of_dominated_convergence
    (fun y => (C * I) * Real.exp (-(ε / 2) * sqn y))
    (Eventually.of_forall fun a' => (hFmeas a').aestronglyMeasurable)
    (Eventually.of_forall fun a' => ae_of_all _ (hFbound a'))
    ((integrable_exp_neg_mul_sqn (by positivity : 0 < ε / 2)).const_mul (C * I))
    (ae_of_all _ fun y => (hFcont y).continuousAt)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
