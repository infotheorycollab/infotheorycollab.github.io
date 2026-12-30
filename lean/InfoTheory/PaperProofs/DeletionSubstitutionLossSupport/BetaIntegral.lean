import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
open Real
open MeasureTheory

theorem beta_real {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ in Set.Ioc 0 1, (x*(1-x))^(s-1)) = Gamma s ^ 2 / Gamma (2*s) := by
  have hp : 0 < (s:ℂ).re := hs
  apply Complex.ofReal_injective
  calc
    _ = Complex.betaIntegral s s := by
      rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hn := sub_nonneg.mpr hx.2
      dsimp only
      rw [mul_rpow hx.1.le hn,Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,
        Complex.ofReal_cpow hn,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one]
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hp,
        show (s:ℂ)+s = ((2*s:ℝ):ℂ) by push_cast; ring,
        Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_pow,sq]

theorem beta_standard (k : ℕ) :
    (∫ x : ℝ in Set.Ioc 0 1, √(x*(1-x))^k) =
      Gamma (1+(k:ℝ)/2)^2 / Gamma (2+k) := by
  rw [← show 2*(1+(k:ℝ)/2) = 2+k by ring, ← beta_real (by positivity : 0 < 1+(k:ℝ)/2)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [Real.sqrt_eq_rpow,← rpow_mul_natCast (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2))]
  congr 1
  ring

run_cmd do
  for result in #[``beta_real, ``beta_standard] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
