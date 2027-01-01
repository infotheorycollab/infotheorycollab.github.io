import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionWeightLimit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianGronwallAbsoluteContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSubsolutionMeasurability

/-! The finite envelope for the limiting compression integrand. -/

noncomputable section

open MeasureTheory Set Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The exact right integrand of Theorem 4(a). -/
def compressionRhsIntegrand {b c d1 D1 w : ℝ}
    (sub : AdmissibleSubsolution b c d1 D1 w) (T s : ℝ) : ℝ :=
  (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + T))

theorem AdmissibleSubsolution.W_continuousOn_actual {b c d1 D1 w : ℝ}
    (hw : 0 ≤ w) (sub : AdmissibleSubsolution b c d1 D1 w)
    (hLam : IntegrableOn sub.lam (Ioc 0 w)) : ContinuousOn sub.W (Icc 0 w) := by
  have h := (absolutelyContinuousOnInterval_exp_intervalIntegral hw hLam).continuousOn
  rw [uIcc_of_le hw] at h
  refine h.congr fun s hs => ?_
  change sub.W s = exp (∫ u in 0..s, sub.lam u)
  rw [intervalIntegral.integral_of_le hs.1]
  rfl

theorem compressionRhsIntegrand_bounds {b c d1 D1 w T s : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (sub : AdmissibleSubsolution b c d1 D1 w)
    (hLam : IntegrableOn sub.lam (Ioc 0 w)) (hT : 0 ≤ T) (hs : s ∈ Ioc 0 w) :
    0 ≤ compressionRhsIntegrand sub T s ∧ compressionRhsIntegrand sub T s ≤ 1 := by
  have hNonnegLam : 0 ≤ᵐ[volume.restrict (Ioc s w)] sub.lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Ioc 0 w := ⟨hs.1.trans hu.1, hu.2⟩
    exact (lambdaPsi0_supergradient hb hb₁ hc₀ hc₁ hu'.1.le (sub.u_gt_d u hu')).1
  have hRatio := sub.W_ratio_eq_exp_neg_integral hLam ⟨hs.1.le, hs.2⟩
  have hRatioNonneg : 0 ≤ sub.W s / sub.W w := by
    rw [hRatio]
    exact (exp_pos _).le
  have hRatioLe : sub.W s / sub.W w ≤ 1 := by
    rw [hRatio, ← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr (integral_nonneg_of_ae hNonnegLam))
  have hOne : 0 < 1 + T := by positivity
  have hFactor : 0 ≤ 1 - dFn b c s / (1 + T) ∧ 1 - dFn b c s / (1 + T) ≤ 1 := by
    refine ⟨sub_nonneg.mpr ((div_le_one hOne).mpr ((dFn_le_one hb hc₀ hc₁ hs.1.le).trans ?_)), ?_⟩
    · linarith
    · exact sub_le_self _ (div_nonneg (dFn_pos hc₁ hs.1.le).le hOne.le)
  have hDen : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs.1.le
  have hFrac : 0 ≤ 1 / (1 + s) ∧ 1 / (1 + s) ≤ 1 :=
    ⟨div_nonneg zero_le_one hDen.le, (div_le_one hDen).mpr (le_add_of_nonneg_right hs.1.le)⟩
  have hSq : (sub.W s / sub.W w) ^ 2 ≤ 1 := by
    nlinarith
  unfold compressionRhsIntegrand
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hFrac.1) hFactor.1, ?_⟩
  have hWF : (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) ≤ 1 := by nlinarith
  nlinarith

theorem compressionRhsIntegrand_integrable {b c d1 D1 w T : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc₀ : 0 < c) (hc₁ : c < 1) (hw : 0 < w) (hT : 0 ≤ T)
    (sub : AdmissibleSubsolution b c d1 D1 w) :
    IntegrableOn (compressionRhsIntegrand sub T) (Ioc 0 w) := by
  have hLam := sub.lam_integrable_actual hb hb₁ hc₀ hc₁ hw
  have hMeas : Measurable (fun s : ℝ => 1 - dFn b c s / (1 + T)) := by
    unfold dFn muFn
    exact measurable_const.sub ((((measurable_const.add measurable_id).div
      (measurable_const.add (measurable_id.mul measurable_const))).pow_const (-b)).div_const _)
  have hW' := (sub.W_continuousOn_actual hw.le hLam).mono Ioc_subset_Icc_self
  have hW : AEStronglyMeasurable sub.W (volume.restrict (Ioc 0 w)) :=
    hW'.aestronglyMeasurable measurableSet_Ioc
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
  · unfold compressionRhsIntegrand
    have hWeight : AEMeasurable (fun s : ℝ => (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)))
        (volume.restrict (Ioc 0 w)) := ((hW.aemeasurable.div_const _).pow_const 2).mul
          ((measurable_const.div (measurable_const.add measurable_id)).aemeasurable)
    exact (hWeight.mul hMeas.aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := compressionRhsIntegrand_bounds hb hb₁ hc₀ hc₁ sub hLam hT hs
    simpa only [Real.norm_of_nonneg h.1] using h.2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
