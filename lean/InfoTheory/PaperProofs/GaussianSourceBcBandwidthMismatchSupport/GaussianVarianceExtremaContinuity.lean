import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.XpmProperties

/-! Joint continuity of the compression variance extremizers at the determinant floor. -/

noncomputable section

open Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The domain of `(b,M,d)` at positive determinant floor and nondegenerate bandwidth. -/
def varianceExtremaDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ p.2.1}

private theorem continuousAt_Mcurve_sub_mean (p : ℝ × ℝ × ℝ) (hp : p ∈ varianceExtremaDomain)
    {x : ℝ} (hx : 0 < x) : ContinuousAt (fun q : ℝ × ℝ × ℝ => Mcurve q.1 q.2.2 x - q.2.1) p := by
  have hB : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  have hM : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hd : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hB' : ContinuousAt (fun q : ℝ × ℝ × ℝ => 1 - q.1) p := continuousAt_const.sub hB
  have hNonzero : 1 - p.1 ≠ 0 := (sub_pos.mpr hp.2.1).ne'
  have hB₁ : ContinuousAt (fun q : ℝ × ℝ × ℝ => 1 / (1 - q.1)) p :=
    continuousAt_const.div hB' hNonzero
  have hB₂ : ContinuousAt (fun q : ℝ × ℝ × ℝ => -q.1 / (1 - q.1)) p := hB.neg.div hB' hNonzero
  have hPowD : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2 ^ (1 / (1 - q.1))) p :=
    (Real.continuousAt_rpow_of_ne (p.2.2, 1 / (1 - p.1)) hp.2.2.1.ne').comp₂ hd hB₁
  have hPowX : ContinuousAt (fun q : ℝ × ℝ × ℝ => x ^ (-q.1 / (1 - q.1))) p :=
    (Real.continuous_const_rpow hx.ne').continuousAt.comp hB₂
  unfold Mcurve
  exact ((hB.mul continuousAt_const).add ((hB'.mul hPowD).mul hPowX)).sub hM

/-- The upper variance extremizer is jointly continuous in bandwidth,
mean, and determinant floor, including when the mean equals the floor. -/
theorem xPlus_continuousOn_varianceExtremaDomain :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => xPlus p.1 p.2.1 p.2.2) varianceExtremaDomain := by
  intro p hp
  let X := xPlus p.1 p.2.1 p.2.2
  have hSpec := xPlus_spec hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  change p.2.2 ≤ X ∧ Mcurve p.1 p.2.2 X = p.2.1 at hSpec
  have hd : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hWithin : 𝓝[varianceExtremaDomain] p ≤ 𝓝 p := nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    by_cases hyD : y < p.2.2
    · have hNear := ((tendsto_order.mp hd.tendsto).1 y hyD).filter_mono hWithin
      filter_upwards [hNear, self_mem_nhdsWithin] with q hq hDomain
      exact hq.trans_le (xPlus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2).1
    · obtain ⟨z, hyz, hzX⟩ := exists_between hy
      have hdz := (le_of_not_gt hyD).trans_lt hyz
      have hz : 0 < z := hp.2.2.1.trans hdz
      have hAt := continuousAt_Mcurve_sub_mean p hp hz
      have hCurve := Mcurve_strictMonoOn_right hp.1 hp.2.1 hp.2.2.1 hdz.le hSpec.1 hzX
      rw [hSpec.2] at hCurve
      have hNearCurve := ((tendsto_order.mp hAt.tendsto).2 0 (sub_neg.mpr hCurve)).filter_mono hWithin
      have hNearD := ((tendsto_order.mp hd.tendsto).2 z hdz).filter_mono hWithin
      filter_upwards [hNearCurve, hNearD, self_mem_nhdsWithin] with q hq hqD hDomain
      have hSpecq := xPlus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2
      refine hyz.trans_le ?_
      by_contra! hContra
      have hGt := Mcurve_strictMonoOn_right hDomain.1 hDomain.2.1 hDomain.2.2.1
        hSpecq.1 hqD.le hContra
      rw [hSpecq.2] at hGt
      exact (not_lt_of_ge hGt.le) (sub_neg.mp hq)
  · intro y hy
    have hdy := hSpec.1.trans_lt hy
    have hAt := continuousAt_Mcurve_sub_mean p hp (hp.2.2.1.trans hdy)
    have hCurve := Mcurve_strictMonoOn_right hp.1 hp.2.1 hp.2.2.1 hSpec.1 hdy.le hy
    rw [hSpec.2] at hCurve
    have hNear := ((tendsto_order.mp hAt.tendsto).1 0 (sub_pos.mpr hCurve)).filter_mono hWithin
    have hNearD := ((tendsto_order.mp hd.tendsto).2 y hdy).filter_mono hWithin
    filter_upwards [hNear, hNearD, self_mem_nhdsWithin] with q hq hqD hDomain
    have hSpecq := xPlus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2
    by_contra! hContra
    have hLe := (Mcurve_strictMonoOn_right hDomain.1 hDomain.2.1 hDomain.2.2.1).monotoneOn
      hqD.le hSpecq.1 hContra
    rw [hSpecq.2] at hLe
    exact (not_lt_of_ge hLe) (sub_pos.mp hq)

/-- The lower variance extremizer is jointly continuous on the same
closed-floor domain, including its coincidence with the upper root. -/
theorem xMinus_continuousOn_varianceExtremaDomain :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => xMinus p.1 p.2.1 p.2.2) varianceExtremaDomain := by
  intro p hp
  let X := xMinus p.1 p.2.1 p.2.2
  have hSpec := xMinus_spec hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  change 0 < X ∧ X ≤ p.2.2 ∧ Mcurve p.1 p.2.2 X = p.2.1 at hSpec
  have hd : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hWithin : 𝓝[varianceExtremaDomain] p ≤ 𝓝 p := nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    by_cases hY : 0 < y
    · have hyd := hy.trans_le hSpec.2.1
      have hAt := continuousAt_Mcurve_sub_mean p hp hY
      have hCurve := Mcurve_strictAntiOn_left hp.1 hp.2.1 hp.2.2.1
        ⟨hY, hyd.le⟩ ⟨hSpec.1, hSpec.2.1⟩ hy
      rw [hSpec.2.2] at hCurve
      have hNear := ((tendsto_order.mp hAt.tendsto).1 0 (sub_pos.mpr hCurve)).filter_mono hWithin
      have hNearD := ((tendsto_order.mp hd.tendsto).1 y hyd).filter_mono hWithin
      filter_upwards [hNear, hNearD, self_mem_nhdsWithin] with q hq hqD hDomain
      have hSpecq := xMinus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2
      by_contra! hContra
      have hLe := (Mcurve_strictAntiOn_left hDomain.1 hDomain.2.1 hDomain.2.2.1).antitoneOn
        ⟨hSpecq.1, hSpecq.2.1⟩ ⟨hY, hqD.le⟩ hContra
      rw [hSpecq.2.2] at hLe
      exact (not_lt_of_ge hLe) (sub_pos.mp hq)
    · filter_upwards [self_mem_nhdsWithin] with q hDomain
      exact (le_of_not_gt hY).trans_lt (xMinus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2).1
  · intro y hy
    by_cases hdY : p.2.2 < y
    · have hNear := ((tendsto_order.mp hd.tendsto).2 y hdY).filter_mono hWithin
      filter_upwards [hNear, self_mem_nhdsWithin] with q hq hDomain
      exact (xMinus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2).2.1.trans_lt hq
    · obtain ⟨z, hXz, hzy⟩ := exists_between hy
      have hzd := hzy.trans_le (le_of_not_gt hdY)
      have hz : 0 < z := hSpec.1.trans hXz
      have hAt := continuousAt_Mcurve_sub_mean p hp hz
      have hCurve := Mcurve_strictAntiOn_left hp.1 hp.2.1 hp.2.2.1
        ⟨hSpec.1, hSpec.2.1⟩ ⟨hz, hzd.le⟩ hXz
      rw [hSpec.2.2] at hCurve
      have hNear := ((tendsto_order.mp hAt.tendsto).2 0 (sub_neg.mpr hCurve)).filter_mono hWithin
      have hNearD := ((tendsto_order.mp hd.tendsto).1 z hzd).filter_mono hWithin
      filter_upwards [hNear, hNearD, self_mem_nhdsWithin] with q hq hqD hDomain
      have hSpecq := xMinus_spec hDomain.1 hDomain.2.1 hDomain.2.2.1 hDomain.2.2.2
      refine (lt_of_not_ge fun hContra => ?_).trans hzy
      have hLe := (Mcurve_strictAntiOn_left hDomain.1 hDomain.2.1 hDomain.2.2.1).antitoneOn
        ⟨hz, hqD.le⟩ ⟨hSpecq.1, hSpecq.2.1⟩ hContra
      rw [hSpecq.2.2] at hLe
      exact (not_lt_of_ge hLe) (sub_neg.mp hq)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
