import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw

/-! Finite second moments of the conditional relay cells, including the null-cell version. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Every conditional relay cell has a finite second moment. On a null cell the selected
conditional law is the original shifted Gaussian. -/
theorem relaySlice_sq_integrable (S : ℝ) (f : Fin M × Fin K) :
    Integrable (nsq : V n → ℝ) (c.relaySliceKernel S f) := by
  let a := Real.sqrt S • c.x f.1
  let F (z : V n) := ENNReal.ofReal (nsq z)
  let D (z : V n) := ENNReal.ofReal (gd 1 (z - a))
  have hF : Measurable F := measurable_nsq.ennreal_ofReal
  have hI : Integrable (fun z : V n => nsq (a + z)) (gam n 1) := by
    refine ((integrable_const (nsq a)).add integrable_nsq_gam_one |>.const_mul 2).mono'
      (measurable_nsq.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    change nsq (a + z) ≤ 2 * (nsq a + nsq z)
    rw [nsq_add]
    have h := nsq_nonneg (a - z)
    rw [nsq_sub] at h
    linarith
  have hDF : (∫⁻ z, F z * D z) < ∞ := by
    rw [← lintegral_gam_shift_one a hF]
    have h := (hasFiniteIntegral_iff_norm _).1 hI.hasFiniteIntegral
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)] using h
  let d (z : V n) := ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 z)
  have hd : Measurable d := (c.measurable_relaySliceDensity S f.1 f.2).ennreal_ofReal
  refine ⟨measurable_nsq.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  change (∫⁻ z, ENNReal.ofReal ‖nsq z‖ ∂(volume.withDensity d)) < ∞
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  change (∫⁻ z, F z ∂(volume.withDensity d)) < ∞
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hF]
  change (∫⁻ z, d z * F z) < ∞
  simp only [mul_comm (d _) (F _)]
  by_cases hq : c.relayIndexMass S f.2 f.1 = 0
  · have hEq : d = D := by
      funext z
      simp [d, D, a, relaySliceDensity, hq]
    rwa [hEq]
  · have hMass : ENNReal.ofReal (c.relayIndexMass S f.2 f.1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne measureReal_nonneg (Ne.symm hq))).ne'
    have hBound :=
      (c.relaySlice_lintegral S f.1 f.2 hF).trans_le (setLIntegral_le_lintegral _ (fun z => F z * D z))
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.mul_top hMass] at hBound
    exact hDF.ne (top_le_iff.mp hBound)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
