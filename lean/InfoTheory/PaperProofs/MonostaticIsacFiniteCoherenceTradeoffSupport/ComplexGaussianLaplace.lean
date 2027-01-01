module

public import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.Ibp1D
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace integral for the shifted squared norm of a complex Gaussian vector

The scalar square-completion formula factors over the independent real and imaginary
coordinates. Fubini then gives the expectation in Lemma 2 and the diagonal quadratic-form
Laplace transform used in the inverse-Wishart proof.
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-- Standard circular complex normal, with independent real coordinates of variance one half. -/
def standardComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map Complex.equivRealProdCLM.symm

instance : IsProbabilityMeasure standardComplexGaussian :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- The product probability law for independent standard complex normal coordinates. -/
def standardComplexGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ ↦ standardComplexGaussian

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (standardComplexGaussianPi ι) := by
  unfold standardComplexGaussianPi
  infer_instance

private theorem integral_gaussian_half_sq_laplace (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, Real.exp (-t * (m + z)^2) ∂gaussianReal 0 (1 / 2) =
      (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-m^2 * (t / (1 + t))) := by
  have hshift := gaussianReal_map_const_add (μ := 0) (v := (1 / 2 : ℝ≥0)) m
  rw [zero_add] at hshift
  calc
    _ = ∫ x, Real.exp (-t * x^2) ∂gaussianReal m (1 / 2) := by
      rw [← hshift, integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-(x - m)^2) *
        Real.exp (-t * x^2) := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul, gaussianPDFReal_def]
      norm_num [NNReal.coe_div]
      ring_nf
      rw [mul_right_comm, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]
    _ = _ := real_gaussian_half_sq_laplace m ht

private theorem complex_norm_add_sq (m : ℂ) (z : ℝ × ℝ) :
    ‖m + Complex.equivRealProdCLM.symm z‖ ^ 2 =
      (m.re + z.1)^2 + (m.im + z.2)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im, pow_two]

theorem integral_complex_gaussian_sq_laplace (m : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, Real.exp (-t * ‖m + z‖^2) ∂standardComplexGaussian =
      (1 + t)⁻¹ * Real.exp (-‖m‖^2 * (t / (1 + t))) := by
  have hpos : 0 < 1 + t := by linarith
  rw [standardComplexGaussian,
    integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable (by fun_prop)]
  calc
    _ = ∫ z : ℝ × ℝ, Real.exp (-t * (m.re + z.1)^2) * Real.exp (-t * (m.im + z.2)^2)
        ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [complex_norm_add_sq, mul_add, Real.exp_add]
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ ↦ Real.exp (-t * (m.re + x)^2))
        (fun y : ℝ ↦ Real.exp (-t * (m.im + y)^2)),
        integral_gaussian_half_sq_laplace _ ht, integral_gaussian_half_sq_laplace _ ht]
      have hpow : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ)) =
          (1 + t)⁻¹ := by
        rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg hpos.le, Real.rpow_one]
      rw [mul_mul_mul_comm, hpow, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
      congr 2
      ring

/-- Factor the Laplace transform of a diagonal quadratic form through Gaussian coordinates. -/
theorem integral_complex_gaussian_diagonal_laplace {ι : Type*} [Fintype ι]
    (m : ι → ℂ) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, Real.exp (-t * ∑ i, lam i * ‖m i + z i‖^2) ∂standardComplexGaussianPi ι =
      ∏ i, (1 + t * lam i)⁻¹ * Real.exp (-‖m i‖^2 * (t * lam i / (1 + t * lam i))) := by
  unfold standardComplexGaussianPi
  calc
    _ = ∫ z : ι → ℂ, ∏ i, Real.exp (-(t * lam i) * ‖m i + z i‖^2)
        ∂Measure.pi (fun _ ↦ standardComplexGaussian) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    _ = _ := by
      rw [integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (-(t * lam i) * ‖m i + x‖^2))]
      exact Finset.prod_congr rfl fun i _ ↦
        integral_complex_gaussian_sq_laplace (m i) (mul_nonneg ht (hlam i))

theorem integral_complex_gaussian_norm_laplace {d : ℕ} (m : Fin d → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, Real.exp (-t * ∑ i, ‖m i + z i‖^2) ∂standardComplexGaussianPi (Fin d) =
      (1 + t) ^ (-(d : ℝ)) * Real.exp (-(∑ i, ‖m i‖^2) * (t / (1 + t))) := by
  have hpos : 0 < 1 + t := by linarith
  calc
    _ = ∏ i : Fin d, (1 + t)⁻¹ * Real.exp (-‖m i‖^2 * (t / (1 + t))) := by
      simpa only [one_mul, mul_one] using
        integral_complex_gaussian_diagonal_laplace m (fun _ ↦ 1) (fun _ ↦ zero_le_one) ht
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]

/-- Fubini for the reciprocal of a nonnegative continuous statistic shifted by a positive constant. -/
theorem integral_shifted_reciprocal_eq_laplace {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hw : Continuous w) (hnn : ∀ z, 0 ≤ w z) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, 1 / (w z + δ) ∂μ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-δ * t) * ∫ z, Real.exp (-t * w z) ∂μ := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let f : Ω → ℝ → ℝ := fun z t ↦ Real.exp (-(w z + δ) * t)
  have hbound : Integrable (fun t : ℝ ↦ Real.exp (-δ * t)) ν :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) _
  have hmeas : Measurable (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    fun_prop
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (hbound.comp_snd μ).mono hmeas.aestronglyMeasurable
    have hmem : ∀ᵐ t ∂ν, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hmem] with p hp
    simp only [Function.uncurry, f, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (by linarith [hnn p.1]) (le_of_lt (show 0 < p.2 from hp))
  calc
    _ = ∫ z, (∫ t, f z t ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      have hneg : -(w z + δ) < 0 := by linarith [hnn z]
      change 1 / (w z + δ) = ∫ t in Ioi (0 : ℝ), Real.exp (-(w z + δ) * t)
      rw [integral_exp_mul_Ioi hneg]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    _ = ∫ t, (∫ z, f z t ∂μ) ∂ν := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change Real.exp (-(w z + δ) * t) = Real.exp (-δ * t) * Real.exp (-t * w z)
      rw [← Real.exp_add]
      congr 1
      ring

/-- The expectation in Lemma 2 is exactly the scalar Laplace integral. -/
theorem complex_gaussian_reciprocal_eq_phi1D {d : ℕ} (m : Fin d → ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫ z, 1 / ((∑ i, ‖m i + z i‖^2) + δ) ∂standardComplexGaussianPi (Fin d) =
      phi1D d δ (∑ i, ‖m i‖^2) := by
  rw [integral_shifted_reciprocal_eq_laplace _ (by fun_prop)
      (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ,
      ← laplace_eq_phi1D hδ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [integral_complex_gaussian_norm_laplace m ht.le, mul_assoc]

/-- Lemma 2 for an actual complex normal vector with positive noncentrality. -/
theorem lem_1d_ibp_complex_gaussian {d : ℕ} (_hd : 1 ≤ d) (m : Fin d → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ (d : ℝ) - 2 + δ) (hρ : 0 < ∑ i, ‖m i‖^2) :
    ∫ z, 1 / ((∑ i, ‖m i + z i‖^2) + δ) ∂standardComplexGaussianPi (Fin d) <
      1 / ((∑ i, ‖m i‖^2) + (d : ℝ) - 2 + δ) := by
  rw [complex_gaussian_reciprocal_eq_phi1D m hδ]
  convert lem_1d_ibp_integral hδ ha hρ using 1; ring

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
