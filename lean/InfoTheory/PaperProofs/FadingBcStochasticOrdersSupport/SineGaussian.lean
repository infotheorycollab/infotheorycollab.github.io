import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikePosterior

/-! Fourier moments of the real standard Gaussian in the sinusoidal layer. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

theorem fading_gaussian_trig (t : ℝ) :
    (∫ x, Real.cos (t*x) ∂γ) = Real.exp (-(t^2)/2) ∧
    (∫ x, Real.sin (t*x) ∂γ) = 0 := by
  let f := fun x : ℝ => Complex.exp ((↑(t*x) : ℂ)*Complex.I)
  have hf : Integrable f γ := by
    apply Integrable.of_bound (by unfold f; fun_prop) 1
    exact Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have h : (∫ x, f x ∂γ) = (Real.exp (-(t^2)/2) : ℂ) := by
    have h := charFun_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0)) t
    rw [charFun_apply_real] at h
    simpa [f,Complex.ofReal_exp, neg_div] using h
  have hr : (∫ x, (f x).re ∂γ) = (∫ x, f x ∂γ).re := integral_re hf
  have hi : (∫ x, (f x).im ∂γ) = (∫ x, f x ∂γ).im := integral_im hf
  rw [h] at hr hi
  exact ⟨by simpa only [f,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re] using hr,
    by simpa only [f,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im] using hi⟩

private theorem cos_integrable (t : ℝ) : Integrable (fun x => Real.cos (t*x)) γ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one (t*x)

private theorem sin_integrable (t : ℝ) : Integrable (fun x => Real.sin (t*x)) γ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by simpa using Real.abs_sin_le_one (t*x)

theorem fading_gaussian_sine_shift (u t : ℝ) :
    (∫ x, Real.sin (u+t*x) ∂γ) = Real.exp (-(t^2)/2) * Real.sin u := by
  simp_rw [Real.sin_add]
  rw [integral_add ((cos_integrable t).const_mul _) ((sin_integrable t).const_mul _),
    integral_const_mul, integral_const_mul, (fading_gaussian_trig t).1, (fading_gaussian_trig t).2]
  ring

theorem fading_gaussian_sine_square (t : ℝ) :
    (∫ x, Real.sin (t*x)^2 ∂γ) = (1 - Real.exp (-(2*t^2)))/2 := by
  simp_rw [Real.sin_sq_eq_half_sub, ← mul_assoc]
  rw [integral_sub (integrable_const _) ((cos_integrable (2*t)).div_const _), integral_div, integral_div,
    (fading_gaussian_trig (2*t)).1, integral_const, probReal_univ,one_smul,
    show -((2*t)^2)/2 = -(2*t^2) by ring]
  ring

open Lean in
run_cmd do
  for result in #[``fading_gaussian_trig, ``fading_gaussian_sine_shift,
      ``fading_gaussian_sine_square] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
