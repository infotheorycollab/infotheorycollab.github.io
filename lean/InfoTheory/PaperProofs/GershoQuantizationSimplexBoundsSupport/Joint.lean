import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Mixed

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

set_option maxHeartbeats 600000 in
theorem joint_anti {r s c d t : ℝ} (hr : 0 < r) (hc : 0 < c) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (h : r ≤ s) (k : c ≤ d) :
    joint s d t ≤ joint r c t := by
  have hs := hr.trans_le h
  have hd := hc.trans_le k
  have hn := sub_nonneg.mpr ht'
  unfold joint secondR mixedR unsignedU radial slopeR
  gcongr

theorem joint_upper {r c t : ℝ} (hr : 1.05 ≤ r) (hc : 0.914 ≤ c) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : joint r c t ≤ 0.85 := by
  apply le_trans (joint_anti (by norm_num) (by norm_num) ht ht' hr hc)
  unfold joint secondR mixedR unsignedU radial slopeR
  norm_num
  nlinarith [sq_nonneg (t-1/2),mul_nonneg ht (sub_nonneg.mpr ht')]

theorem joint_lower {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hs : r ≤ 1.17) (hd : c ≤ 0.915) : 0.36 < joint r c 1 := by
  apply lt_of_lt_of_le _ (joint_anti hr hc zero_le_one le_rfl hs hd)
  norm_num [joint,secondR,mixedR,unsignedU,radial,slopeR]

theorem joint_integral {w : ℝ} (hw : 48/43 ≤ w) :
    deriv (fun x => deriv (flagJ x) (48/43)) w ≤ 0.85 := by
  have h : 0 < w := by linarith
  have hu : (0:ℝ) < 48/43 := by norm_num
  rw [(mixed_flagJ h hu).deriv]
  have hc : ContinuousOn (kernelM w (48/43)) (Icc 0 1) :=
    (kernelM_cont hu).comp (f := fun v => (w,v)) (by fun_prop) (fun v hv => ⟨h,hv⟩)
  have b : (∫ v in (0:ℝ)..1, kernelM w (48/43) v) ≤ ∫ _ in (0:ℝ)..1, (0.85:ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const ?_
    intro v hv
    apply joint_upper
    · rw [le_sqrt (by norm_num) (blend_pos h hu hv).le]
      unfold blend
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg v)]
    · rw [le_sqrt (by norm_num) (by norm_num)]
      norm_num
    · exact sq_nonneg _
    · nlinarith [hv.1,hv.2]
  simpa using b

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
