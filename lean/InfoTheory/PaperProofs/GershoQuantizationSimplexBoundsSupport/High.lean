import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Joint
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cstar

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem mixed_small {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (fun x => deriv (flagj x) u) (joint (√w) (√(3*u/4)) 1) w := by
  have dr := (hasDerivAt_id' w).sqrt hw.ne'
  apply (joint_deriv (r := Real.sqrt) (c := √(3*u/4)) (t := 1)
    (sqrt_pos.mpr hw) (by positivity) dr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with y hy
  exact (smallU hy hu).deriv

theorem C_deriv {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (fun x => scalarC x u)
      ((simplexTau*deriv (fun x => deriv (flagJ x) u) w -
        3*(simplexTau*joint (√w) (√(3*u/4)) 1))/2) w := by
  have a := ((mixed_flagJ hw hu).differentiableAt.hasDerivAt.const_mul simplexTau).const_add (17/16)
  have b := ((mixed_small hw hu).const_mul simplexTau).const_add (9/16)
  apply ((a.sub (b.const_mul 3)).div_const 2).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with y hy
  rw [scalarC_identity hy hu,H_deriv hy hu,F_deriv hy hu]
  rfl

theorem C_decreasing :
    StrictAntiOn (fun x => scalarC x (48/43)) (Icc (48/43) (1.17^2)) := by
  have hu : (0:ℝ) < 48/43 := by norm_num
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro w hw
    exact (C_deriv (hu.trans_le hw.1) hu).continuousAt.continuousWithinAt
  · intro w hw
    have hv : w ∈ Icc (48/43) (1.17^2) := interior_subset hw
    have h := hu.trans_le hv.1
    rw [(C_deriv h hu).deriv]
    have hr : √w ≤ 1.17 := by rw [sqrt_le_iff]; exact ⟨by norm_num,hv.2⟩
    have hc : √(3*(48/43)/4) ≤ (0.915:ℝ) := by
      rw [sqrt_le_iff]; norm_num
    have hj := joint_lower (sqrt_pos.mpr h) (by positivity) hr hc
    have ht : 0 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
    have a := mul_le_mul_of_nonneg_left (joint_integral hv.1) ht.le
    have b := mul_lt_mul_of_pos_left hj ht
    linarith

theorem C_endpoint : 0.002 < scalarC (49/36) (48/43) := by
  have hw : (0:ℝ)<49/36 := by norm_num
  have hu : (0:ℝ)<48/43 := by norm_num
  have h := endpoint_Hu.1
  have e : √((49:ℝ)/36) = 7/6 := by
    rw [show (49:ℝ)/36 = (7/6)^2 by norm_num, sqrt_sq (by norm_num)]
  have b : √(3*(48/43)/4) ≤ (0.915:ℝ) := by rw [sqrt_le_iff]; norm_num
  have hU : 0.5803 < unsignedU (√(49/36)) (√(3*(48/43)/4)) 1 := by
    rw [e]
    apply lt_of_lt_of_le (b := unsignedU (7/6) 0.915 1)
    · norm_num [unsignedU,radial,slopeR]
    · unfold unsignedU radial slopeR
      simp only [sub_self,zero_mul,zero_add]
      gcongr
  have hs : 0.98256 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  have hm := mul_lt_mul_of_pos_left hU (show 0 < simplexTau by linarith)
  rw [scalarC_identity hw hu, F_deriv hw hu,(smallU hw hu).deriv]
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
