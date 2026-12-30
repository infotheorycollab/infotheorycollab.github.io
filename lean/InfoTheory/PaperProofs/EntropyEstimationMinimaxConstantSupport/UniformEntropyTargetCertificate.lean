import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BesselRemainderConvergence

/-! Draft: a single rational target-evaluation error on a bounded node set. -/
open Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The rational target quadrature error is bounded uniformly for rational
entropy coordinates between zero and the fixed rational endpoint. -/
theorem entropyTarget_rational_certificate_uniform {T Y y : ℚ}
    (hT : 1 ≤ T) (hy : 0 ≤ y) (hyY : y ≤ Y) {N M : ℕ}
    (hN : 0 < N) (hM : 2*(T*Y) ≤ ((M : ℚ)+1)^2) :
    |entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature T y N M : ℝ)| ≤
      (1/(T : ℝ)) + ((Y : ℝ)+2)*((T : ℝ)-1)^2/(N : ℝ) +
        ((T : ℝ)-1)*(besselRationalRemainder (T*Y) M : ℝ) := by
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have hty : T*y ≤ T*Y := mul_le_mul_of_nonneg_left hyY hT0
  have hMy : 2*(T*y) ≤ ((M : ℚ)+1)^2 := by linarith
  have h := entropyTarget_rational_certificate hT hy hN hMy
  have hrem : (besselRationalRemainder (T*y) M : ℝ) ≤
      (besselRationalRemainder (T*Y) M : ℝ) := by
    exact_mod_cast bessel_rational_remainder_mono (mul_nonneg hT0 hy) hty M
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  have hmesh : 0 ≤ ((T : ℝ)-1)^2/(N : ℝ) := by positivity
  have hA := mul_le_mul_of_nonneg_right (show (y : ℝ)+2 ≤ (Y : ℝ)+2 by linarith) hmesh
  have hB := mul_le_mul_of_nonneg_left hrem (sub_nonneg.mpr hT')
  have hA' : ((y : ℝ)+2)*((T : ℝ)-1)^2/(N : ℝ) ≤
      ((Y : ℝ)+2)*((T : ℝ)-1)^2/(N : ℝ) := by
    simpa only [mul_div_assoc] using hA
  exact h.trans (by linarith)

run_cmd do
  for declaration in #[``entropyTarget_rational_certificate_uniform] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
