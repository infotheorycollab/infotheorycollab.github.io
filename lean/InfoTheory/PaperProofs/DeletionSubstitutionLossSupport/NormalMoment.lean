import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BetaIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
open Real
open MeasureTheory ProbabilityTheory

theorem gamma_full (k : ℕ) :
    (∫ x : ℝ, |x|^k * exp (-(1/2)*x^2)) =
      (2:ℝ)^(((k:ℝ)+1)/2) * Gamma (((k:ℝ)+1)/2) := by
  let f (x : ℝ) := |x|^k * exp (-(1/2)*x^2)
  have hi : Integrable f := by
    have hh := integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0:ℝ)<1/2) (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k:ℝ))
    simpa [f,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] using hh.norm
  have h : (∫ x : ℝ in Set.Iic 0, f x) = ∫ x : ℝ in Set.Ioi 0, f x := by
    simpa [f] using (integral_comp_neg_Ioi 0 f).symm
  have hh : (∫ x : ℝ in Set.Ioi 0, f x) =
      (2:ℝ)^(((k:ℝ)+1)/2) * (1/2) * Gamma (((k:ℝ)+1)/2) := by
    have h1 := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k:ℝ)) (by norm_num : (0:ℝ)<1/2)

    have he : (1/2:ℝ)^(-((k:ℝ)+1)/2) = (2:ℝ)^(((k:ℝ)+1)/2) := by
      rw [one_div,inv_rpow (by norm_num : (0:ℝ)≤2),neg_div,
        rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv]
    rw [he] at h1
    apply Eq.trans _ h1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [f,abs_of_pos (show 0 < x from hx)]
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hi,Set.compl_Ioi,h,hh]
  ring

noncomputable def normalized (y : ℝ) := |y|/√2

theorem normal_moment (k : ℕ) :
    (∫ y, normalized y ^ k ∂gaussianReal 0 1) = Gamma (((k:ℝ)+1)/2) / √π := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have he (y : ℝ) : gaussianPDFReal 0 1 y • normalized y^k =
      ((√(2*π))⁻¹ / (√2)^k) * (|y|^k * exp (-(1/2)*y^2)) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,normalized,div_pow]
    rw [show -y^2/2 = -(1/2)*y^2 by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,gamma_full]
  have hp : (2:ℝ)^(((k:ℝ)+1)/2) = (√2)^k * √2 := by
    rw [Real.sqrt_eq_rpow,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [hp,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem normal_integrable (k : ℕ) :
    Integrable (fun y => normalized y ^ k) (gaussianReal 0 1) := by
  by_contra h
  have he := integral_undef h
  rw [normal_moment] at he
  exact (div_pos (Gamma_pos_of_pos (by positivity : 0 < ((k:ℝ)+1)/2))
    (by positivity : 0 < √π)).ne' he

run_cmd do
  for result in #[``gamma_full, ``normal_moment, ``normal_integrable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
