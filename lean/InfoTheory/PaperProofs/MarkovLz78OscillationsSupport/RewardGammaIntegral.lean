import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier transform of an exponential renewal reward

An individual term `e^{-rz}` in the second derivative contributes the
logarithmic reward `r e^x exp(-r e^x)`. Its Fourier transform is the
gamma factor times the logarithmic phase of `r`.
-/

noncomputable section

open MeasureTheory Set Complex

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A logarithmic renewal reward atom multiplied by the Fourier character. -/
def tiltedRewardAtom (u r x : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (u : ℂ)) * (x : ℂ)) *
    ((r * Real.exp x * Real.exp (-(r * Real.exp x)) : ℝ) : ℂ)

private theorem tiltedRewardAtom_translate (u : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    tiltedRewardAtom u r x =
      Complex.exp (Complex.I * (u : ℂ) * (Real.log r : ℂ)) *
        tiltedRewardAtom u 1 (x + Real.log r) := by
  have hexp : Real.exp (x + Real.log r) = r * Real.exp x := by
    rw [Real.exp_add, Real.exp_log hr, mul_comm]
  have hphase :
      Complex.exp (-(Complex.I * (u : ℂ)) * (x : ℂ)) =
        Complex.exp (Complex.I * (u : ℂ) * (Real.log r : ℂ)) *
          Complex.exp (-(Complex.I * (u : ℂ)) * ((x + Real.log r : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [tiltedRewardAtom, hexp, one_mul]
  rw [← mul_assoc, ← hphase]

private theorem tiltedRewardAtom_unit_substitute (u x : ℝ) :
    tiltedRewardAtom u 1 x = Real.exp x •
      ((Real.exp (-Real.exp x) : ℂ) *
        (Real.exp x : ℂ) ^ (1 - Complex.I * (u : ℂ) - 1)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  unfold tiltedRewardAtom
  rw [Complex.real_smul]
  simp only [one_mul, Complex.ofReal_mul]
  have hphase : (x : ℂ) * (1 - Complex.I * (u : ℂ) - 1) =
      -(Complex.I * (u : ℂ)) * (x : ℂ) := by ring
  rw [hphase]
  ring

/-- A single exponential reward gives the exact gamma factor in Appendix B. -/
theorem integral_tiltedRewardAtom (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, tiltedRewardAtom u r x) =
      Complex.exp (Complex.I * (u : ℂ) * (Real.log r : ℂ)) *
        Complex.Gamma (1 - Complex.I * (u : ℂ)) := by
  simp_rw [tiltedRewardAtom_translate u hr, integral_const_mul,
    integral_add_right_eq_self (tiltedRewardAtom u 1)]
  congr 1
  rw [Complex.Gamma_eq_integral (by simp [Complex.mul_re]), Complex.GammaIntegral,
    ← MeasureTheory.integral_comp_exp]
  exact integral_congr_ae (ae_of_all _ (tiltedRewardAtom_unit_substitute u))

private theorem norm_tiltedRewardAtom (u r x : ℝ) (hr : 0 < r) :
    ‖tiltedRewardAtom u r x‖ = r * Real.exp x * Real.exp (-(r * Real.exp x)) := by
  rw [tiltedRewardAtom, norm_mul, Complex.norm_exp]
  have hre : (-(Complex.I * (u : ℂ)) * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

private theorem integrable_tiltedRewardAtom (u : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (tiltedRewardAtom u r) := by
  have hrho : Integrable (fun x : ℝ => Real.exp x * Real.exp (-Real.exp x)) :=
    (MeasureTheory.integrable_comp_exp (fun y : ℝ => Real.exp (-y))).2
      (integrableOn_exp_neg_Ioi 0)
  have hcont : Continuous (tiltedRewardAtom u 1) := by unfold tiltedRewardAtom; fun_prop
  have hunit : Integrable (tiltedRewardAtom u 1) :=
    hrho.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [norm_tiltedRewardAtom u 1 x one_pos, one_mul])
  rw [funext (tiltedRewardAtom_translate u hr)]
  exact (hunit.comp_add_right (Real.log r)).const_mul _

/-- An absolutely summable family of exponential reward terms can be
integrated term by term, with no extra lower bound on the rates. -/
theorem integral_tsum_tiltedRewardAtom {ι : Type*} [Countable ι]
    (u : ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (w : ι → ℂ)
    (hw : Summable (fun i => ‖w i‖)) :
    (∫ x : ℝ, ∑' i, w i * tiltedRewardAtom u (r i) x) =
      Complex.Gamma (1 - Complex.I * (u : ℂ)) *
        ∑' i, w i * Complex.exp (Complex.I * (u : ℂ) * (Real.log (r i) : ℂ)) := by
  have hmass (i : ι) : (∫ x : ℝ, ‖tiltedRewardAtom u (r i) x‖) = 1 := by
    have h := integral_tiltedRewardAtom 0 (hr i)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      sub_zero, Complex.Gamma_one] at h
    have hreal (x : ℝ) : tiltedRewardAtom 0 (r i) x =
        ((‖tiltedRewardAtom u (r i) x‖ : ℝ) : ℂ) := by
      rw [norm_tiltedRewardAtom u (r i) x (hr i)]
      simp [tiltedRewardAtom]
    rw [funext hreal, integral_complex_ofReal] at h
    exact_mod_cast h
  have hnorm (i : ι) : (∫ x : ℝ, ‖w i * tiltedRewardAtom u (r i) x‖) = ‖w i‖ := by
    simp_rw [norm_mul, integral_const_mul, hmass, mul_one]
  rw [← integral_tsum_of_summable_integral_norm
    (fun i => (integrable_tiltedRewardAtom u (hr i)).const_mul (w i))]
  · have hterm (i : ι) : (∫ x : ℝ, w i * tiltedRewardAtom u (r i) x) =
        (w i * Complex.exp (Complex.I * (u : ℂ) * (Real.log (r i) : ℂ))) *
          Complex.Gamma (1 - Complex.I * (u : ℂ)) := by
      rw [integral_const_mul, integral_tiltedRewardAtom u (hr i)]
      ring
    simp_rw [hterm, tsum_mul_right]
    rw [mul_comm]
  · simpa only [hnorm] using hw

end InfoTheory.PaperProofs.MarkovLz78Oscillations
