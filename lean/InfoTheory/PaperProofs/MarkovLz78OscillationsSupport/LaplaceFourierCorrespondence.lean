import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.InteriorFourierDerivatives
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedLaplaceRates
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier

/-! The Fourier and geometric-rate expressions for the scaled second
derivatives coincide on the positive real axis. -/

noncomputable section

open Complex

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The phase-weighted amplitude of a finite collection of rate bases. -/
def rateFourierAmplitude {ι : Type*} [Fintype ι] (d : ℝ) (a : ι → ℝ) (w : ι → ℂ) (k : ℤ) : ℂ :=
  ∑ j, w j * Complex.exp (I * (k : ℂ) * ((2 * Real.pi / d : ℝ) : ℂ) * (a j : ℂ))

private theorem fourier_phase_eq_rate_frequency (d : ℝ) (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle d) = Complex.exp (I * (k : ℂ) * ((2 * Real.pi / d : ℝ) : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem fourierKernel_mul_frequency_difference {u : ℝ} (hu : u ≠ 0) :
    ((I * (u : ℂ)) ^ 2 + I * (u : ℂ)) * PosMarkov.fourierKernel u =
      Complex.Gamma (1 - I * (u : ℂ)) := by
  let q := I * (u : ℂ)
  have hq : q ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  have h1q : 1 + q ≠ 0 := by
    have hRe : (1 + q).re = 1 := by simp [q, Complex.mul_re]
    intro h
    exact one_ne_zero (hRe.symm.trans (congrArg Complex.re h))
  change (q ^ 2 + q) * (Complex.Gamma (1 - q) / (q * (1 + q))) = _
  rw [show q ^ 2 + q = q * (1 + q) by ring, mul_div_assoc', mul_div_cancel_left₀ _ (mul_ne_zero hq h1q)]

/-- The first two differentiated harmonic series together equal the
periodized rates, after adding the mean spectral weight. -/
theorem weighted_periodizedLaplaceRates_eq_kernelDerivatives {ι : Type*} [Fintype ι]
    {d : ℝ} (hd : 0 < d) (a : ι → ℝ) (w : ι → ℂ) (x : ℝ) :
    let ω := 2 * Real.pi / d
    let b := rateFourierAmplitude d a w
    (∑ j, w j * (periodizedLaplaceRates d (a j) x : ℂ)) =
      (∑ j, w j) + kernelDerivativeSeries ω b 1 (x : ℂ) + kernelDerivativeSeries ω b 2 (x : ℂ) := by
  intro ω b
  let f := fun y : ℝ => ∑ j, w j * (periodizedLaplaceRates d (a j) y : ℂ)
  let ν := fun k : ℤ => I * (k : ℂ) * (ω : ℂ)
  let A := ∑ j, ‖w j‖
  let mean := fun k : ℤ => if k = 0 then ∑ j, w j else 0
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAmp (k : ℤ) : ‖b k‖ ≤ A := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hTermCont (j : ι) : Continuous (fun y : ℝ => w j * (periodizedLaplaceRates d (a j) y : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_periodizedLaplaceRates hd (a j))).const_mul _
  have hCont : Continuous f := continuous_finsetSum _ fun j _ => hTermCont j
  have hPer : Function.Periodic f d := fun y => by
    simp only [f, periodizedLaplaceRates_periodic d _ y]
  have hCoeff (k : ℤ) : fourierCoeffOn hd f k = b k * Complex.Gamma (1 - ν k) := by
    unfold f
    rw [fourierCoeffOn_finsetSum hd Finset.univ
      (fun j y => w j * (periodizedLaplaceRates d (a j) y : ℂ))
      (fun j _ => (hTermCont j).continuousOn)]
    simp_rw [fourierCoeffOn.const_mul, fourierCoeffOn_periodizedLaplaceRates hd]
    dsimp only [b, rateFourierAmplitude, ν, ω]
    simp only [Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    simp only [mul_assoc]
  have hDel (k : ℤ) (hk : k ≠ 0) :
      (ν k ^ 2 + ν k) * PosMarkov.fourierKernel ((k : ℝ) * ω) = Complex.Gamma (1 - ν k) := by
    have hu : (k : ℝ) * ω ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) hω.ne'
    simpa only [ν, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using fourierKernel_mul_frequency_difference hu
  have hTermEq (y : ℝ) (k : ℤ) :
      fourierCoeffOn hd f k * fourier k (y : AddCircle d) =
        mean k + kernelDerivativeTerm ω b 1 k (y : ℂ) + kernelDerivativeTerm ω b 2 k (y : ℂ) := by
    rw [hCoeff, fourier_phase_eq_rate_frequency]
    by_cases hk : k = 0
    · simp [hk, mean, kernelDerivativeTerm, b, rateFourierAmplitude, ν, Complex.Gamma_one]
    · rw [← hDel k hk]
      simp only [mean, ite_eq_right hk, zero_add, kernelDerivativeTerm, pow_one]
      dsimp only [ν, ω]
      ring
  have hSumMean : Summable mean := (hasSum_ite_eq 0 (∑ j, w j)).summable
  have hSum (y : ℝ) (m : ℕ) : Summable (fun k => kernelDerivativeTerm ω b m k (y : ℂ)) := by
    refine summable_kernelDerivativeTerm_of_interior hω b hA hAmp m ?_
    change |(y : ℂ).im| < Real.pi / 2
    rw [Complex.ofReal_im, abs_zero]
    exact half_pos Real.pi_pos
  have hCoeSum : Summable (fourierCoeffOn hd f) := by
    refine ((hSumMean.add (hSum 0 1)).add (hSum 0 2)).congr fun k => ?_
    simpa only [fourier_phase_eq_rate_frequency, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      (hTermEq 0 k).symm
  calc
    f x = ∑' k, fourierCoeffOn hd f k * fourier k (x : AddCircle d) :=
      (hasSum_fourierCoeffOn_periodic hd hPer hCont hCoeSum x).tsum_eq.symm
    _ = _ := by
      simp_rw [hTermEq x]
      rw [((hSumMean.add (hSum x 1)).tsum_add (hSum x 2)), hSumMean.tsum_add (hSum x 1)]
      dsimp only [mean]
      rw [(hasSum_ite_eq 0 (∑ j, w j)).tsum_eq]
      rfl

end InfoTheory.PaperProofs.MarkovLz78Oscillations
