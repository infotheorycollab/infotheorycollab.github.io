module

public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance Hessian for an additive Gaussian channel

An observation exponentially tilts the input law by its Gaussian likelihood ratio. Along
any real direction the log output density ratio differs from the posterior cumulant
generating function by a constant. This identifies its pointwise directional Hessian.
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory NNReal

variable {ι : Type*} [Fintype ι]

/-- Log likelihood ratio of an observation with and without a fixed input, for independent
real Gaussian noise coordinates of variance `v`. -/
def gaussianLogLikelihoodRatio (v : ℝ) (y x : ι → ℝ) : ℝ :=
  (∑ i, (y i * x i - (x i)^2 / 2)) / v

/-- Normalized Gaussian posterior for observing `y` under prior `μ`. -/
def gaussianPosterior (μ : Measure (ι → ℝ)) (v : ℝ) (y : ι → ℝ) : Measure (ι → ℝ) :=
  μ.tilted (gaussianLogLikelihoodRatio v y)

/-- Output likelihood ratio against the zero-input Gaussian noise density. -/
def gaussianOutputRatio (μ : Measure (ι → ℝ)) (v : ℝ) (y : ι → ℝ) : ℝ :=
  ∫ x, Real.exp (gaussianLogLikelihoodRatio v y x) ∂μ

/-- Density of the independent real Gaussian coordinates after adding a fixed input. -/
def gaussianConditionalDensity (v : ℝ≥0) (x y : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (x i) v (y i)

/-- The exponential tilt is the actual conditional Gaussian density divided by the noise
density, evaluated at the same observation. -/
theorem gaussianConditionalDensity_div_noise {v : ℝ≥0} (hv : 0 < v) (x y : ι → ℝ) :
    gaussianConditionalDensity v x y / gaussianConditionalDensity v 0 y =
      Real.exp (gaussianLogLikelihoodRatio (v : ℝ) y x) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  unfold gaussianConditionalDensity gaussianLogLikelihoodRatio
  rw [← Finset.prod_div_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [gaussianPDFReal_def, Pi.zero_apply, sub_zero]
  have hnorm : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hnorm, ← Real.exp_sub]
  congr 1
  field_simp
  ring

theorem gaussianOutputRatio_eq_density_div_noise (μ : Measure (ι → ℝ))
    {v : ℝ≥0} (hv : 0 < v) (y : ι → ℝ) :
    gaussianOutputRatio μ (v : ℝ) y =
      (∫ x, gaussianConditionalDensity v x y ∂μ) / gaussianConditionalDensity v 0 y := by
  unfold gaussianOutputRatio
  simp_rw [← gaussianConditionalDensity_div_noise hv, integral_div]

/-- A uniform in-input bound follows by completing the square in every coordinate. -/
theorem gaussianLogLikelihoodRatio_le {v : ℝ} (hv : 0 < v) (y x : ι → ℝ) :
    gaussianLogLikelihoodRatio v y x ≤ (∑ i, (y i)^2 / 2) / v := by
  apply div_le_div_of_nonneg_right _ hv.le
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x i - y i)]

private theorem integrable_gaussian_likelihood (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    {v : ℝ} (hv : 0 < v) (y : ι → ℝ) :
    Integrable (fun x ↦ Real.exp (gaussianLogLikelihoodRatio v y x)) μ := by
  refine (integrable_const (Real.exp ((∑ i, (y i)^2 / 2) / v))).mono ?_ ?_
  · unfold gaussianLogLikelihoodRatio
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (gaussianLogLikelihoodRatio_le hv y x)

private theorem gaussianLogLikelihoodRatio_line (v t : ℝ) (y u x : ι → ℝ) :
    gaussianLogLikelihoodRatio v (y + t • u) x =
      gaussianLogLikelihoodRatio v y x + t * ((∑ i, u i * x i) / v) := by
  unfold gaussianLogLikelihoodRatio
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i, ((y i + t * u i) * x i - (x i)^2 / 2)) =
      (∑ i, (y i * x i - (x i)^2 / 2)) + t * (∑ i, u i * x i) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  ring

/-- Gaussian posterior linear statistics have every exponential moment, even for a prior
without moment assumptions. -/
theorem integrableExpSet_gaussian_posterior (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 0 < v) (y u : ι → ℝ) :
    integrableExpSet (fun x ↦ (∑ i, u i * x i) / v) (gaussianPosterior μ v y) = univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  simp only [integrableExpSet, Set.mem_ofPred_eq, gaussianPosterior]
  refine (integrable_tilted_iff (integrable_gaussian_likelihood μ hv y)
    (fun x : ι → ℝ ↦ Real.exp (t * ((∑ i : ι, u i * x i) / v)))).mpr ?_
  refine (integrable_gaussian_likelihood μ hv (y + t • u)).congr ?_
  filter_upwards with x
  rw [smul_eq_mul, ← Real.exp_add, gaussianLogLikelihoodRatio_line]

/-- The log output density ratio along a line is a translate of the posterior cumulant
generating function of the corresponding linear statistic. -/
theorem log_gaussian_output_ratio_line (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 0 < v) (y u : ι → ℝ) (t : ℝ) :
    Real.log (gaussianOutputRatio μ v (y + t • u)) =
      Real.log (gaussianOutputRatio μ v y) +
        cgf (fun x ↦ (∑ i, u i * x i) / v) (gaussianPosterior μ v y) t := by
  have hy : 0 < gaussianOutputRatio μ v y := integral_exp_pos (integrable_gaussian_likelihood μ hv y)
  have hyt : 0 < gaussianOutputRatio μ v (y + t • u) :=
    integral_exp_pos (integrable_gaussian_likelihood μ hv (y + t • u))
  have hMGF : mgf (fun x ↦ (∑ i, u i * x i) / v) (gaussianPosterior μ v y) t =
      gaussianOutputRatio μ v (y + t • u) / gaussianOutputRatio μ v y := by
    unfold mgf gaussianPosterior
    rw [integral_tilted, gaussianOutputRatio, gaussianOutputRatio, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul, gaussianLogLikelihoodRatio_line, Real.exp_add]
    ring
  rw [cgf, hMGF, Real.log_div hyt.ne' hy.ne']
  ring

set_option maxHeartbeats 650000 in
/-- Pointwise Tweedie curvature of the log output density ratio in any real direction. -/
theorem log_gaussian_output_ratio_directional_curvature
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) (y u : ι → ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.log (gaussianOutputRatio μ v (y + t • u))) 0 =
      v⁻¹ ^ 2 * Var[fun x ↦ ∑ i, u i * x i; gaussianPosterior μ v y] := by
  let q : (ι → ℝ) → ℝ := fun x ↦ (∑ i, u i * x i) / v
  have hν : IsProbabilityMeasure (gaussianPosterior μ v y) :=
    isProbabilityMeasure_tilted (integrable_gaussian_likelihood μ hv y)
  have hInt : (0 : ℝ) ∈ interior (integrableExpSet q (gaussianPosterior μ v y)) := by
    have hSet : integrableExpSet q (gaussianPosterior μ v y) = univ :=
      integrableExpSet_gaussian_posterior μ hv y u
    rw [hSet]
    simp
  rw [show (fun t : ℝ ↦ Real.log (gaussianOutputRatio μ v (y + t • u))) =
    (fun t ↦ Real.log (gaussianOutputRatio μ v y) + cgf q (gaussianPosterior μ v y) t) from
      funext (log_gaussian_output_ratio_line μ hv y u)]
  rw [iteratedDeriv_const_add (by decide : 0 < 2), ← variance_tilted_mul hInt]
  simp only [zero_mul, tilted_const, q, div_eq_inv_mul, variance_const_mul]

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
