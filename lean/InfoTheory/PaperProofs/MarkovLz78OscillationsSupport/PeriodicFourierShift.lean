import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedReward
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Translating the argument of a periodic profile gives the exact phase
used by the leading term of the complex balance expansion. -/

noncomputable section

open Complex MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Argument translation multiplies a lattice-period Fourier coefficient
by the positive character of the translation. -/
theorem fourierCoeffOn_periodic_translate {d : ℝ} (hd : 0 < d) {f : ℝ → ℂ}
    (hf : Function.Periodic f d) (a : ℝ) (k : ℤ) :
    fourierCoeffOn hd (fun x => f (x + a)) k =
      fourier k (a : AddCircle d) * fourierCoeffOn hd f k := by
  let g := fun x : ℝ => fourier (-k) (x : AddCircle d) * f x
  let ph := fourier k (a : AddCircle d)
  have hPer : Function.Periodic g d := fun x => by
    dsimp only [g]
    rw [AddCircle.coe_add_period, hf x]
  have hMul (x : ℝ) : ph * fourier (-k) ((x + a : ℝ) : AddCircle d) = fourier (-k) (x : AddCircle d) := by
    dsimp only [ph]
    simp_rw [fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm : (fun x : ℝ => fourier (-k) (x : AddCircle d) * f (x + a)) = fun x => ph * g (x + a) := by
    funext x
    dsimp only [g]
    rw [← mul_assoc, hMul]
  have hIntegral := hPer.intervalIntegral_add_eq a 0
  rw [zero_add] at hIntegral
  simp_rw [fourierCoeffOn_zero_eq_integral hd]
  rw [hterm, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
    zero_add, add_comm d a, hIntegral, Complex.real_smul, Complex.real_smul]
  ring

/-- The Fourier coefficient is linear under subtraction of continuous
interval profiles. -/
theorem fourierCoeffOn_sub_on_Icc {d : ℝ} (hd : 0 < d) (k : ℤ) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d)) :
    fourierCoeffOn hd (fun x => f x - g x) k = fourierCoeffOn hd f k - fourierCoeffOn hd g k := by
  have hm : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle d)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' d)
  have hInt := intervalIntegral.integral_sub (μ := volume)
    ((hm.continuousOn.mul hf).intervalIntegrable_of_Icc hd.le)
    ((hm.continuousOn.mul hg).intervalIntegrable_of_Icc hd.le)
  simp only [Pi.mul_apply] at hInt
  simp_rw [fourierCoeffOn_zero_eq_integral hd, mul_sub]
  rw [hInt, smul_sub]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
