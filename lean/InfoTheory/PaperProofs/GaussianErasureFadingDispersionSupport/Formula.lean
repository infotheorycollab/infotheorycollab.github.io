import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Operational

/-! # Closed form of the dispersion and its comparison with constant-amplitude words -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma inv_sfun_bounds {P : ℝ} (hP : 0 < P) (h : ℝ) : 0 ≤ 1 / sfun P h ∧ 1 / sfun P h ≤ 1 :=
  ⟨(one_div_pos.2 (sfun_pos hP h)).le, (div_le_one (sfun_pos hP h)).2 (one_le_sfun hP h)⟩

lemma bfun_eq {P : ℝ} (hP : 0 < P) (h : ℝ) : bfun P h = (1 - 1 / sfun P h) / (2 * P) := by
  have := (sfun_pos hP h).ne'
  have h2 : (1 + P * h ^ 2) ≠ 0 := this
  unfold bfun sfun; field_simp; ring

lemma measurable_inv_sfun (P : ℝ) : Measurable fun h => 1 / sfun P h :=
  measurable_const.div (measurable_sfun P)

lemma integrable_inv_sfun {P : ℝ} (hP : 0 < P) : Integrable (fun h => 1 / sfun P h) μH :=
  .of_bound (measurable_inv_sfun P).aestronglyMeasurable 1 (.of_forall fun h => by
    rw [Real.norm_of_nonneg (inv_sfun_bounds hP h).1]; exact (inv_sfun_bounds hP h).2)

lemma integrable_inv_sfun_sq {P : ℝ} (hP : 0 < P) :
    Integrable (fun h => (1 / sfun P h) ^ 2) μH :=
  .of_bound ((measurable_inv_sfun P).pow_const 2).aestronglyMeasurable 1 (.of_forall fun h => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_sfun_bounds hP h).1 (inv_sfun_bounds hP h).2)

lemma bbar_eq {P : ℝ} (hP : 0 < P) :
    bbar μH P = (1 - ∫ h, 1 / sfun P h ∂μH) / (2 * P) := by
  unfold bbar
  simp_rw [bfun_eq hP]
  rw [integral_div, integral_sub (integrable_const _) (integrable_inv_sfun hP)]
  simp

lemma afour_eq {P : ℝ} (hP : 0 < P) :
    2 * P ^ 2 * afour μH P =
      ((∫ h, (1 / sfun P h) ^ 2 ∂μH) - (∫ h, 1 / sfun P h ∂μH) ^ 2) / 2 := by
  have h1 : bsq μH P = (1 - 2 * (∫ h, 1 / sfun P h ∂μH) + ∫ h, (1 / sfun P h) ^ 2 ∂μH) /
      (4 * P ^ 2) := by
    have e : ∀ h, bfun P h ^ 2 =
        ((1 - 2 * (1 / sfun P h)) + (1 / sfun P h) ^ 2) / (4 * P ^ 2) := fun h => by
      rw [bfun_eq hP, div_pow]; ring
    have k1 : Integrable (fun h => 1 - 2 * (1 / sfun P h)) μH :=
      (integrable_const _).sub ((integrable_inv_sfun hP).const_mul 2)
    unfold bsq
    simp_rw [e]
    rw [integral_div, integral_add k1 (integrable_inv_sfun_sq hP),
      integral_sub (integrable_const _) ((integrable_inv_sfun hP).const_mul 2),
      integral_const_mul]
    simp
  rw [afour, h1, bbar_eq hP]
  field_simp
  ring

/-- **Closed form.** `V = Var c(H) + (1 - (E[1 / s(H)]) ^ 2) / 2`. -/
theorem dispersion_eq {P : ℝ} (hP : 0 < P) :
    dispersion μH P = (∫ h, cfun P h ^ 2 ∂μH) - (∫ h, cfun P h ∂μH) ^ 2 +
      (1 - (∫ h, 1 / sfun P h ∂μH) ^ 2) / 2 := by
  rw [dispersion, disp, bbar_eq hP]
  field_simp
  ring

/-- At a constant-amplitude symbol `x ^ 2 = P` the one-use variance is smaller than the
dispersion by half the variance of `1 / s(H)`. -/
theorem flat_variance {P : ℝ} (hP : 0 < P) (hc3 : Integrable (fun h => cfun P h ^ 3) μH) :
    Var[fun o => idens P (cfun P) (√P) (receive (√P) o); useLaw μH] = dispersion μH P -
      ((∫ h, (1 / sfun P h) ^ 2 ∂μH) - (∫ h, 1 / sfun P h ∂μH) ^ 2) / 2 := by
  rw [variance_idens hP (isTrunc_self hP hc3), ← afour_eq hP, dispersion]
  have h1 : √P ^ 2 = P := Real.sq_sqrt hP.le
  have h2 : √P ^ 4 = P ^ 2 := by
    rw [show √P ^ 4 = (√P ^ 2) ^ 2 by ring, h1]
  rw [h1, h2]; ring

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
