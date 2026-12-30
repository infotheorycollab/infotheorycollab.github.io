import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPolynomialMoments

/-! Monomial moments under the clipped Gaussian input's exponential bound. -/

noncomputable section

open MeasureTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_nonneg measurable_sqn)

/-- A power of one plus the energy is integrable against any smaller
exponential weight than the one supplied by the prior. -/
theorem integrable_one_add_sqn_pow_mul_exp {d : ℕ} {μ : Measure (Fin d → ℝ)} {a b : ℝ}
    (hExp : Integrable (fun u => exp (a * sqn u)) μ) (hb : b < a) (m : ℕ) :
    Integrable (fun u => (1 + sqn u) ^ m * exp (b * sqn u)) μ := by
  have hBase : Integrable (fun u => exp (b * sqn u)) μ := by
    simpa only [pow_zero, one_mul] using integrable_sqn_pow_mul_exp hExp hb 0
  have hMoment := integrable_sqn_pow_mul_exp hExp hb m
  have hDom : Integrable (fun u => (2 : ℝ) ^ m * ((1 + sqn u ^ m) * exp (b * sqn u))) μ := by
    refine ((hBase.add hMoment).const_mul ((2 : ℝ) ^ m)).congr (ae_of_all _ fun u => ?_)
    change (2 : ℝ) ^ m * (exp (b * sqn u) + sqn u ^ m * exp (b * sqn u)) =
      (2 : ℝ) ^ m * ((1 + sqn u ^ m) * exp (b * sqn u))
    ring
  have hSqn : Measurable (sqn (n := d)) := measurable_sqn
  have hMeas : Measurable (fun u : Fin d → ℝ => (1 + sqn u) ^ m * exp (b * sqn u)) :=
    ((measurable_const.add hSqn).pow_const m).mul (measurable_exp.comp (hSqn.const_mul b))
  refine hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hU : 0 ≤ sqn u := sqn_nonneg _
  have hBound : (1 + sqn u) ^ m ≤ (2 : ℝ) ^ m * (1 + sqn u ^ m) := by
    by_cases h : sqn u ≤ 1
    · exact (pow_le_pow_left₀ (by positivity) (show 1 + sqn u ≤ 2 by linarith) m).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [pow_nonneg hU m]))
    · have h₂ : 1 + sqn u ≤ 2 * sqn u := by linarith [lt_of_not_ge h]
      refine (pow_le_pow_left₀ (by positivity) h₂ m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (exp_pos _).le), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hBound (exp_pos _).le

/-- A real multivariate monomial indexed by its coordinate exponents. -/
def gaussianInputMonomial {d : ℕ} (m : Fin d → ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, u i ^ m i

theorem gaussianInputMonomial_measurable {d : ℕ} (m : Fin d → ℕ) :
    Measurable (gaussianInputMonomial m) := by
  unfold gaussianInputMonomial
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply (X := fun _ : Fin d => ℝ) i).pow_const (m i)

theorem gaussianInputMonomial_add {d : ℕ} (m q : Fin d → ℕ) (u : Fin d → ℝ) :
    gaussianInputMonomial (m + q) u = gaussianInputMonomial m u * gaussianInputMonomial q u := by
  simp only [gaussianInputMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem gaussianInputMonomial_single {d : ℕ} (i : Fin d) (m : ℕ) (u : Fin d → ℝ) :
    gaussianInputMonomial (Pi.single i m) u = u i ^ m := by
  unfold gaussianInputMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem gaussianInputMonomial_abs_le {d : ℕ} (m : Fin d → ℕ) (u : Fin d → ℝ) :
    |gaussianInputMonomial m u| ≤ (1 + sqn u) ^ (∑ i : Fin d, m i) := by
  have hCoord (i : Fin d) : |u i| ≤ 1 + sqn u := by
    have hUi : u i ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    nlinarith only [sq_nonneg (|u i| - 1 / 2), sq_abs (u i), hUi]
  rw [gaussianInputMonomial, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i) (m i))

theorem gaussianInputMonomial_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)} {a : ℝ}
    (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ) (m : Fin d → ℕ) :
    Integrable (gaussianInputMonomial m) μ := by
  have hDom : Integrable (fun u : Fin d → ℝ => (1 + sqn u) ^ (∑ i : Fin d, m i)) μ := by
    simpa only [zero_mul, exp_zero, mul_one] using
      integrable_one_add_sqn_pow_mul_exp hExp ha (∑ i : Fin d, m i)
  refine hDom.mono' (gaussianInputMonomial_measurable m).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact gaussianInputMonomial_abs_le m u

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
