import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodEnvelope

/-! Polynomial moments that retain a strictly smaller quadratic exponential. -/

noncomputable section

open MeasureTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_nonneg measurable_sqn)

/-- An integrable quadratic exponential dominates every fixed polynomial
order times a quadratic exponential with a strictly smaller rate. -/
theorem integrable_sqn_pow_mul_exp {d : ℕ} {μ : Measure (Fin d → ℝ)} {a b : ℝ}
    (hExp : Integrable (fun u => Real.exp (a * sqn u)) μ) (hb : b < a) (m : ℕ) :
    Integrable (fun u => (sqn u) ^ m * Real.exp (b * sqn u)) μ := by
  let c := a - b
  let C := (m.factorial : ℝ) / c ^ m
  have hc : 0 < c := sub_pos.mpr hb
  have hcm : 0 < c ^ m := pow_pos hc _
  have hMeas : Measurable (fun u : Fin d → ℝ => (sqn u) ^ m * Real.exp (b * sqn u)) :=
    (measurable_sqn.pow_const m).mul (Real.measurable_exp.comp (measurable_sqn.const_mul b))
  refine (hExp.const_mul C).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hu : 0 ≤ sqn u := sqn_nonneg _
  have hFactorial : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hPower := (div_le_iff₀ hFactorial).mp
    (Real.pow_div_factorial_le_exp (c * sqn u) (mul_nonneg hc.le hu) m)
  have hPoly : (sqn u) ^ m ≤ C * Real.exp (c * sqn u) := by
    calc
      _ = (c * sqn u) ^ m / c ^ m := by rw [mul_pow, mul_comm, mul_div_cancel_right₀ _ hcm.ne']
      _ ≤ (Real.exp (c * sqn u) * (m.factorial : ℝ)) / c ^ m :=
        div_le_div_of_nonneg_right hPower hcm.le
      _ = _ := by unfold C; ring
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu _) (Real.exp_pos _).le)]
  calc
    _ ≤ (C * Real.exp (c * sqn u)) * Real.exp (b * sqn u) :=
      mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
    _ = C * Real.exp (a * sqn u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      unfold c
      ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
