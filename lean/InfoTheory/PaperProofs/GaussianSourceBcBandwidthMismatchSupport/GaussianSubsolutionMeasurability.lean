import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionGronwall

/-! Measurability and integrability of the compression integrating factor. -/

noncomputable section

open MeasureTheory Set Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The right derivative selected by the two compression branches is
measurable on the integration interval for an admissible subsolution. -/
theorem AdmissibleSubsolution.lam_aestronglyMeasurable {b c d1 D1 w : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc : c < 1)
    (sub : AdmissibleSubsolution b c d1 D1 w) :
    AEStronglyMeasurable sub.lam (volume.restrict (Ioc 0 w)) := by
  classical
  let I := Ioc (0 : ℝ) w
  let d := dFn b c
  let q (s : ℝ) := sub.u s / d s
  let xp (s : ℝ) := xPlus b (sub.u s) (d s)
  let fac (s : ℝ) := c / (1 + s * (1 - c))
  let powBranch (s : ℝ) := (1 - (d s / xp s) ^ (1 / (1 - b)))⁻¹
  let a (s : ℝ) := b * (xp s - xMinus b D1 d1)
  let f (s : ℝ) := fac s * (b * xp s)
  let extend (g : ℝ → ℝ) := I.piecewise g (fun _ => 0)
  have hD : ContinuousOn d I := by
    intro s hs
    have hDen : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    have hMu : 0 < (1 + s) / (1 + s * (1 - c)) := div_pos (by linarith [hs.1]) hDen
    exact (((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hDen.ne').rpow_const
        (Or.inl hMu.ne')).continuousWithinAt
  have hQ : ContinuousOn q I :=
    (sub.u_cont.mono Ioc_subset_Icc_self).div hD (fun s hs => (dFn_pos hc hs.1.le).ne')
  have hRoot (s : ℝ) (hs : s ∈ I) : xp s = d s * xPlus b (q s) 1 := by
    have hd := dFn_pos (b := b) hc hs.1.le
    have hdomain : 1 ≤ q s := (one_le_div hd).mpr (sub.u_gt_d s hs).le
    have h := xPlus_homog hb hb₁ zero_lt_one hdomain hd
    change xPlus b (d s * q s) (d s * 1) = d s * xPlus b (q s) 1 at h
    rw [show d s * q s = sub.u s from mul_div_cancel₀ _ hd.ne', mul_one] at h
    exact h
  have hXp : ContinuousOn xp I := by
    have hNorm : ContinuousOn (fun s => xPlus b (q s) 1) I := by
      intro s hs
      have hq : 1 < q s := (one_lt_div (dFn_pos hc hs.1.le)).mpr (sub.u_gt_d s hs)
      have h := (hasDerivAt_b_mul_xPlus hb hb₁ zero_lt_one hq).1.continuousAt.const_mul b⁻¹
      have hEq : (fun r => b⁻¹ * (b * xPlus b r 1)) = fun r => xPlus b r 1 := by
        funext r
        rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      rw [hEq] at h
      exact h.comp_continuousWithinAt (hQ s hs)
    exact (hD.mul hNorm).congr hRoot
  have hFac : ContinuousOn fac I := continuousOn_const.div
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    (fun s hs => by change 1 + s * (1 - c) ≠ 0; nlinarith [hs.1])
  have hXpPos (s : ℝ) (hs : s ∈ I) : 0 < xp s :=
    (dFn_pos hc hs.1.le).trans (xPlus_gt_d hb hb₁ (dFn_pos hc hs.1.le) (sub.u_gt_d s hs))
  have hPow : ContinuousOn powBranch I := by
    intro s hs
    have hR := (hD.div hXp (fun r hr => (hXpPos r hr).ne')) s hs
    have hRatio : 0 < d s / xp s := div_pos (dFn_pos hc hs.1.le) (hXpPos s hs)
    have hPowlt : (d s / xp s) ^ (1 / (1 - b)) < 1 :=
      Real.rpow_lt_one hRatio.le
        ((div_lt_one (hXpPos s hs)).mpr (xPlus_gt_d hb hb₁ (dFn_pos hc hs.1.le) (sub.u_gt_d s hs)))
        (div_pos one_pos (sub_pos.mpr hb₁))
    exact (continuousWithinAt_const.sub (hR.rpow_const (Or.inl hRatio.ne'))).inv₀ (sub_ne_zero.mpr hPowlt.ne')
  have hA : ContinuousOn a I := (hXp.sub continuousOn_const).const_mul b
  have hF : ContinuousOn f I := hFac.mul (hXp.const_mul b)
  have hDen : ContinuousOn (fun s : ℝ => 1 + s) I := (continuous_const.add continuous_id).continuousOn
  have hDenNe (s : ℝ) (hs : s ∈ I) : 1 + s ≠ 0 := by linarith [hs.1]
  have hExtend {g : ℝ → ℝ} (hg : ContinuousOn g I) : Measurable (extend g) :=
    hg.measurable_piecewise continuousOn_const measurableSet_Ioc
  have hM : Measurable (fun s => if extend a s < extend f s then
      extend (fun r => powBranch r / (1 + r)) s else
      extend (fun r => fac r * powBranch r / (1 + r)) s) :=
    Measurable.ite (measurableSet_lt (hExtend hA) (hExtend hF))
      (hExtend (hPow.div hDen hDenNe)) (hExtend ((hFac.mul hPow).div hDen hDenNe))
  refine hM.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  simp only [extend, Set.piecewise_eq_of_mem I _ _ (show s ∈ I from hs)]
  rfl

/-- The compression coefficient has a finite integral at zero without
any separate measurability assumption on the subsolution. -/
theorem AdmissibleSubsolution.lam_integrable_actual {b c d1 D1 w : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc₀ : 0 < c) (hc : c < 1) (hw : 0 < w)
    (sub : AdmissibleSubsolution b c d1 D1 w) : IntegrableOn sub.lam (Ioc 0 w) :=
  sub.lam_integrable hb hb₁ hc₀ hc hw (sub.lam_aestronglyMeasurable hb hb₁ hc)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
