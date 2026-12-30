import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Euler

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem v_chain {w u v : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => t * kernelJ w u t)
      (kernelJ w u v + 2*(w-u)*kernelW w u v) v := by
  have h := blend_pos hw hu hv
  have hc : 0 < √(3*u/4) := by positivity
  have dr : HasDerivAt (fun y => √(blend w u y)) ((w-u)*(2*v)/(2*√(blend w u v))) v := by
    refine HasDerivAt.sqrt (f := fun y => blend w u y) ?_ h.ne'
    convert ((((hasDerivAt_id' v).pow 2).const_mul (w-u)).const_add u) using 1
    <;> norm_num [blend]
  have dc : HasDerivAt (fun _ : ℝ => √(3*u/4)) (0/(2*√(3*u/4))) v := by
    simpa using hasDerivAt_const v (√(3*u/4))
  have diff := radial_differential (r := fun y => √(blend w u y)) (c := fun _ => √(3*u/4))
    (sqrt_pos.mpr h) hc dr dc
  convert (hasDerivAt_id' v).mul diff using 1
  · rfl
  · unfold kernelW kernelJ radial flagj
    ring

theorem flagJ_ode {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    flagJ w u + 2*(w-u)*deriv (fun x => flagJ x u) w = flagj w u := by
  have cj : ContinuousOn (kernelJ w u) (Icc 0 1) :=
    (kernelJ_cont hw).comp (f := fun v => (u,v)) (by fun_prop) (fun v hv => ⟨hu,hv⟩)
  have cw : ContinuousOn (kernelW w u) (Icc 0 1) :=
    (kernelW_cont hu).comp (f := fun v => (w,v)) (by fun_prop) (fun v hv => ⟨hw,hv⟩)
  have ct : ContinuousOn (fun v => 2*(w-u)*kernelW w u v) (Icc 0 1) :=
    continuousOn_const.mul cw
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t*kernelJ w u t) (f' := fun v => kernelJ w u v + 2*(w-u)*kernelW w u v)
    (a := (0:ℝ)) (b := 1)
    (fun v hv => v_chain hw hu (by rwa [uIcc_of_le zero_le_one] at hv))
    ((cj.add ct).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_add (cj.intervalIntegrable_of_Icc zero_le_one)
    (ct.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const_mul,
    one_mul,zero_mul,sub_zero, show kernelJ w u 1 = flagj w u by simp [kernelJ,blend]] at h
  rw [(flagJ_W hw hu).deriv]
  exact h

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
