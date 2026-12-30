import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceEnvelope
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedReward
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RewardGammaIntegral

/-! The Fourier coefficients of the periodized geometric rate series
that occurs in the second derivative identity. -/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The positive Laplace atom in logarithmic coordinates. -/
def logLaplaceAtom (x : ℝ) : ℝ := Real.exp x * Real.exp (-Real.exp x)

private theorem logLaplaceAtom_exp_decay (x : ℝ) : |logLaplaceAtom x| ≤ 2 * Real.exp (-|x|) := by
  rw [abs_of_nonneg (by unfold logLaplaceAtom; positivity)]
  rcases le_or_gt x 0 with h | h
  · rw [abs_of_nonpos h, neg_neg, logLaplaceAtom]
    calc
      _ ≤ Real.exp x * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg _))) (Real.exp_nonneg _)
      _ ≤ _ := by linarith [Real.exp_nonneg x]
  · rw [abs_of_pos h, logLaplaceAtom]
    let E := Real.exp x
    have hE : 0 < E := Real.exp_pos _
    have h := (Real.pow_div_factorial_le_exp E hE.le 2)
    norm_num at h
    have hMul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-E))
    have hCancel : Real.exp E * Real.exp (-E) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change E ^ 2 / 2 ≤ Real.exp E at h
    change E ^ 2 / 2 * Real.exp (-E) ≤ Real.exp E * Real.exp (-E) at hMul
    rw [hCancel] at hMul
    change E * Real.exp (-E) ≤ 2 * Real.exp (-x)
    rw [show Real.exp (-x) = E⁻¹ from Real.exp_neg x, ← div_eq_mul_inv]
    apply (le_div_iff₀ hE).mpr
    nlinarith only [hMul]

/-- The periodized geometric rates, normalized by the period. -/
def periodizedLaplaceRates (d a x : ℝ) : ℝ :=
  d * ∑' n : ℤ, logLaplaceAtom (x + a + (n : ℝ) * d)

/-- In positive real coordinates the periodized atom is precisely the
geometric family of rates in the analytic second derivative formula. -/
theorem periodizedLaplaceRates_eq_geometric (d a x : ℝ) :
    periodizedLaplaceRates d a x =
      d * ∑' n : ℤ, Real.exp x * (Real.exp a * Real.exp d ^ n) *
        Real.exp (-(Real.exp x * (Real.exp a * Real.exp d ^ n))) := by
  unfold periodizedLaplaceRates
  apply congrArg (d * ·)
  refine tsum_congr fun n => ?_
  have hPow : Real.exp ((n : ℝ) * d) = Real.exp d ^ n := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (Real.exp_pos d), Real.log_exp, mul_comm]
  have hRate : Real.exp (x + a + (n : ℝ) * d) = Real.exp x * (Real.exp a * Real.exp d ^ n) := by
    rw [Real.exp_add, Real.exp_add, hPow, mul_assoc]
  exact congrArg (fun t => t * Real.exp (-t)) hRate

theorem periodizedLaplaceRates_periodic (d a : ℝ) :
    Function.Periodic (periodizedLaplaceRates d a) d := by
  intro x
  unfold periodizedLaplaceRates
  apply congrArg (d * ·)
  calc
    _ = ∑' n : ℤ, logLaplaceAtom (x + a + ((n + 1 : ℤ) : ℝ) * d) :=
      tsum_congr fun n => congrArg logLaplaceAtom (by push_cast; ring)
    _ = _ := Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n : ℤ => logLaplaceAtom (x + a + (n : ℝ) * d))

theorem continuous_periodizedLaplaceRates {d : ℝ} (hd : 0 < d) (a : ℝ) :
    Continuous (periodizedLaplaceRates d a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let Q := Real.exp d
  let b := Real.exp a
  let B := Real.exp (x + 1)
  let t := Real.exp (x - 1)
  let u := fun n : ℤ => b * Q ^ n
  have hQ : 1 < Q := Real.one_lt_exp_iff.mpr hd
  have hPos (n : ℤ) : 0 < u n := mul_pos (Real.exp_pos _) (zpow_pos (Real.exp_pos _) _)
  have hSum : Summable (fun n : ℤ => B * (u n * Real.exp (-(t * u n)))) := by
    simpa only [pow_one] using
      (summable_geometricRate_pow_mul_exp hQ (Real.exp_pos (x - 1)) (Real.exp_pos a)
        (m := 1) Nat.one_pos).mul_left B
  have hCont : ContinuousOn (fun y => ∑' n : ℤ,
      Real.exp y * u n * Real.exp (-(Real.exp y * u n))) (Icc (x - 1) (x + 1)) := by
    refine continuousOn_tsum (fun n => ?_) hSum (fun n y hy => ?_)
    · exact (by fun_prop : Continuous (fun y : ℝ =>
        Real.exp y * u n * Real.exp (-(Real.exp y * u n)))).continuousOn
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hLo : t ≤ Real.exp y := Real.exp_le_exp.mpr hy.1
      have hHi : Real.exp y ≤ B := Real.exp_le_exp.mpr hy.2
      calc
        _ ≤ (B * u n) * Real.exp (-(t * u n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hHi (hPos n).le)
            (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hLo (hPos n).le)))
            (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hPos n).le)
        _ = _ := mul_assoc _ _ _
  have hEq : periodizedLaplaceRates d a =
      fun y => d * ∑' n : ℤ, Real.exp y * u n * Real.exp (-(Real.exp y * u n)) :=
    funext (periodizedLaplaceRates_eq_geometric d a)
  rw [hEq]
  exact (hCont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).const_mul _

/-- Each Fourier coefficient of the geometric rate series is the
corresponding gamma integral, including the zeroth harmonic. -/
theorem fourierCoeffOn_periodizedLaplaceRates {d : ℝ} (hd : 0 < d) (a : ℝ) (k : ℤ) :
    let u : ℝ := (k : ℝ) * (2 * Real.pi / d)
    fourierCoeffOn hd (fun x => (periodizedLaplaceRates d a x : ℂ)) k =
      Complex.exp (Complex.I * (u : ℂ) * (a : ℂ)) *
        Complex.Gamma (1 - Complex.I * (u : ℂ)) := by
  intro u
  have hCont : Continuous logLaplaceAtom := by unfold logLaplaceAtom; fun_prop
  have hIntegrable : Integrable (fun x => (logLaplaceAtom x : ℂ)) :=
    (integrable_exp_decay hCont (c := 1) zero_lt_one (by simpa only [neg_one_mul] using logLaplaceAtom_exp_decay)).ofReal
  have hPhase (x : ℝ) : fourier k (x : AddCircle d) =
      Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hTilt (x : ℝ) : fourier (-k) (x : AddCircle d) * (logLaplaceAtom x : ℂ) =
      tiltedRewardAtom u 1 x := by
    unfold tiltedRewardAtom logLaplaceAtom
    simp only [one_mul]
    congr 1
    rw [fourier_coe_apply]
    congr 1
    dsimp only [u]
    push_cast
    ring
  simp only [periodizedLaplaceRates, Complex.ofReal_mul, Complex.ofReal_tsum]
  rw [fourierCoeffOn.const_mul, fourierCoeffOn_periodization_add hIntegrable hd a k, hPhase]
  simp_rw [hTilt]
  rw [integral_tiltedRewardAtom u zero_lt_one, Real.log_one]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, one_div, Complex.real_smul,
    Complex.ofReal_inv, mul_inv_cancel_left₀ (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
