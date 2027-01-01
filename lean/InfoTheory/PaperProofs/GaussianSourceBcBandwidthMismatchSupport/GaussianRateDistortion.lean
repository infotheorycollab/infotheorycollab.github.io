import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Gibbs

/-! The Gaussian squared-error rate-distortion converse. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (gd gd_pos gd_eq continuous_gd sqn pk noise_eq noise_sqn noise_second push_integrable push_integral)

/-- Estimating a standard Gaussian vector with normalized distortion at
most `D > 0` requires at least `(k / 2) log (1 / D)` nats of mutual information. The
estimate can be any measurable function of an arbitrary observation. -/
theorem gaussianRateDistortion_le_jointInformation {A : Type*} [MeasurableSpace A] {k : ℕ}
    (hk : 0 < k) (J : Measure ((Fin k → ℝ) × A)) [IsProbabilityMeasure J]
    (hSource : J.map Prod.fst = awgnNoise k 1)
    {estimate : A → Fin k → ℝ} (hEstimate : Measurable estimate)
    (hErr : Integrable (fun p => sqn (p.1 - estimate p.2)) J) {D : ℝ} (hD : 0 < D)
    (hDistortion : (∫ p, sqn (p.1 - estimate p.2) ∂J) / (k : ℝ) ≤ D) :
    ENNReal.ofReal ((k : ℝ) / 2 * log (1 / D)) ≤
      klDiv J ((awgnNoise k 1).prod (J.map Prod.snd)) := by
  let ν := J.map Prod.snd
  let M := (awgnNoise k 1).prod ν
  let g (p : (Fin k → ℝ) × A) := gd D (p.1 - estimate p.2) / gd 1 p.1
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hg : Measurable g := ((continuous_gd D).measurable.comp
    (measurable_fst.sub (hEstimate.comp measurable_snd))).div
      ((continuous_gd 1).measurable.comp measurable_fst)
  have hgPos (p : (Fin k → ℝ) × A) : 0 < g p :=
    div_pos (gd_pos hD _) (gd_pos zero_lt_one _)
  have hL (y : A) : ∫⁻ x, ENNReal.ofReal (g (x, y)) ∂awgnNoise k 1 = 1 := by
    have hMeas : Measurable (fun x => ENNReal.ofReal (g (x, y))) :=
      hg.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
    rw [noise_eq zero_lt_one,
      lintegral_withDensity_eq_lintegral_mul _ (continuous_gd 1).measurable.ennreal_ofReal hMeas]
    have hCancel (x : Fin k → ℝ) :
        ENNReal.ofReal (gd 1 x) * ENNReal.ofReal (g (x, y)) =
          ENNReal.ofReal (gd D (x - estimate y)) := by
      rw [← ENNReal.ofReal_mul (gd_pos zero_lt_one x).le]
      congr 1
      change gd 1 x * (gd D (x - estimate y) / gd 1 x) = gd D (x - estimate y)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (gd_pos zero_lt_one x).ne']
    simp only [Pi.mul_apply, hCancel]
    simp_rw [sub_eq_add_neg]
    rw [lintegral_add_right_eq_self (fun x : Fin k → ℝ => ENNReal.ofReal (gd D x))]
    have hMass := withDensity_apply (μ := (volume : Measure (Fin k → ℝ)))
      (fun x => ENNReal.ofReal (gd D x)) MeasurableSet.univ
    rw [Measure.restrict_univ, ← noise_eq hD, measure_univ] at hMass
    exact hMass.symm
  have hLtotal : ∫⁻ p, ENNReal.ofReal (g p) ∂M = 1 := by
    rw [lintegral_prod_symm' _ hg.ennreal_ofReal]
    simp_rw [hL]
    simp
  have hgInt : Integrable g M := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hgPos _).le]
    rw [hLtotal]
    exact ENNReal.one_lt_top
  have hgIntegral : ∫ p, g p ∂M = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (hgPos p).le)
      hg.aestronglyMeasurable, hLtotal, ENNReal.toReal_one]
  have hSourceInt : Integrable (fun p : (Fin k → ℝ) × A => sqn p.1) J :=
    push_integrable measurable_fst hSource (by fun_prop) (noise_sqn 1)
  have hSourceValue : (∫ p : (Fin k → ℝ) × A, sqn p.1 ∂J) = (k : ℝ) := by
    rw [push_integral measurable_fst hSource (by fun_prop), noise_second zero_le_one, mul_one]
  have hErrValue : (∫ p, sqn (p.1 - estimate p.2) ∂J) ≤ D * (k : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hDistortion
  have hFraction : (∫ p, sqn (p.1 - estimate p.2) ∂J) / (2 * D) ≤ (k : ℝ) / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact hErrValue.trans_eq (by ring)
  have hLog (p : (Fin k → ℝ) × A) :
      log (g p) = (pk k D - pk k 1) -
        sqn (p.1 - estimate p.2) / (2 * D) + sqn p.1 / 2 := by
    unfold g
    rw [log_div (gd_pos hD _).ne' (gd_pos zero_lt_one _).ne', gd_eq hD, gd_eq zero_lt_one,
      log_exp, log_exp]
    ring
  have hLogInt : Integrable (fun p => log (g p)) J := by
    simp_rw [hLog]
    exact ((integrable_const _).sub (hErr.div_const _)).add (hSourceInt.div_const _)
  have hConstant : pk k D - pk k 1 = (k : ℝ) / 2 * log (1 / D) := by
    unfold pk
    rw [mul_one, log_mul (by positivity : 2 * π ≠ 0) hD.ne',
      log_div one_ne_zero hD.ne', log_one]
    ring
  have hLogValue : (k : ℝ) / 2 * log (1 / D) ≤ ∫ p, log (g p) ∂J := by
    simp_rw [hLog]
    have hPart : Integrable
        (fun p => pk k D - pk k 1 - sqn (p.1 - estimate p.2) / (2 * D)) J :=
      (integrable_const _).sub (hErr.div_const _)
    rw [integral_add hPart (hSourceInt.div_const _)]
    rw [integral_sub (f := fun _ => pk k D - pk k 1) (integrable_const _) (hErr.div_const _),
      integral_div, integral_div, hSourceValue, integral_const, probReal_univ, one_smul, hConstant]
    linarith only [hFraction]
  change _ ≤ klDiv J M
  by_cases hTop : klDiv J M = ∞
  · rw [hTop]
    exact le_top
  have hGibbs := (GaussianDhtAffineBridge.integral_log_le_klDiv_add_log hTop hg
    (fun p => (hgPos p).le) hgInt (ae_of_all _ hgPos) hLogInt).2
  rw [hgIntegral, log_one, add_zero] at hGibbs
  exact (ENNReal.ofReal_le_iff_le_toReal hTop).2 (hLogValue.trans hGibbs)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
