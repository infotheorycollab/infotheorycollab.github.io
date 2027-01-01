module

public import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ChannelModel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The Laplace transform of the concrete squared magnitude in Lemma 3(a). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap.ChannelModel

private theorem gaussian_half_quadratic (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-(u * (a + x) ^ 2)) ∂gaussianReal 0 (1 / 2)) =
      Real.exp (-(u * a ^ 2 / (1 + u))) / Real.sqrt (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have hne : (1 : ℝ) + u ≠ 0 := ne_of_gt hpos
  have h_complete (x : ℝ) :
      -x ^ 2 - u * (a + x) ^ 2 =
        -(u * a ^ 2 / (1 + u)) - (1 + u) * (x + (u * a / (1 + u))) ^ 2 := by
    field_simp [hne]
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : NNReal) ≠ 0)]
  have hpdf (x : ℝ) : gaussianPDFReal 0 (1 / 2) x =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
    unfold gaussianPDFReal
    norm_num
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [mul_comm (Real.sqrt 2), mul_assoc, inv_mul_cancel₀ hsqrt2, mul_one]
  simp_rw [hpdf, smul_eq_mul, mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, h_complete,
    sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  have h_shift := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => Real.exp (-(1 + u) * x ^ 2)) (u * a / (1 + u))
  rw [integral_const_mul]
  simp only [neg_mul] at h_shift ⊢
  have h_gauss : (∫ x : ℝ, Real.exp (-((1 + u) * x ^ 2))) = Real.sqrt (Real.pi / (1 + u)) := by
    simpa only [neg_mul] using integral_gaussian (1 + u)
  rw [h_shift, h_gauss, Real.sqrt_div Real.pi_pos.le]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hpos]

/-- For `Z ∼ CN(0,1)` and `s,u ≥ 0`, the transform of `|√s + Z|²` is
`(1+u)⁻¹ exp(-su/(1+u))`. -/
theorem radial_laplace {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (∫ z, Real.exp (-(u * ‖(Real.sqrt s : ℂ) + z‖ ^ 2)) ∂complexGaussian 1) =
      Real.exp (-(s * u / (1 + u))) / (1 + u) := by
  unfold complexGaussian
  rw [integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable (by fun_prop)]
  have hIntegrand (x : ℝ × ℝ) :
      Real.exp (-(u * ‖(Real.sqrt s : ℂ) + Complex.equivRealProdCLM.symm x‖ ^ 2)) =
        Real.exp (-(u * (Real.sqrt s + x.1) ^ 2)) * Real.exp (-(u * (0 + x.2) ^ 2)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply,
      ← Real.exp_add]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add]
    congr 1
    ring
  simp_rw [hIntegrand]
  rw [Real.toNNReal_div (by norm_num : (0 : ℝ) ≤ 1), Real.toNNReal_one, Real.toNNReal_ofNat]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (-(u * (Real.sqrt s + x) ^ 2)))
    (fun x : ℝ => Real.exp (-(u * ((0 : ℝ) + x) ^ 2))),
    gaussian_half_quadratic _ hu, gaussian_half_quadratic _ hu, Real.sq_sqrt hs]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith)]
  ring_nf

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap.ChannelModel
