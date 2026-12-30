import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Global

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

noncomputable def kernelW (w u v : ℝ) :=
  -v^2 * kernelJ w u v * slopeR (√(blend w u v)) (√(3*u/4))

theorem kernelW_deriv {w u v : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun y => kernelJ y u v) (kernelW w u v) w := by
  have h := blend_pos hw hu hv
  have hc : 0 < √(3*u/4) := by positivity
  have dr : HasDerivAt (fun y => √(blend y u v)) (v^2/(2*√(blend w u v))) w := by
    refine HasDerivAt.sqrt (f := fun y => blend y u v) ?_ h.ne'
    convert ((((hasDerivAt_id' w).sub_const u).mul_const (v^2)).const_add u) using 1
    <;> norm_num [blend]
  have dc : HasDerivAt (fun _ : ℝ => √(3*u/4)) (0/(2*√(3*u/4))) w := by
    simpa using hasDerivAt_const w (√(3*u/4))
  convert radial_differential (r := fun y => √(blend y u v)) (c := fun _ => √(3*u/4))
    (sqrt_pos.mpr h) hc dr dc using 1
  · rfl
  · unfold kernelW kernelJ radial flagj
    ring

theorem kernelW_cont {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun z : ℝ × ℝ => kernelW z.1 u z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold kernelW kernelJ flagj slopeR blend
  fun_prop (disch :=
    intro z hz
    have hw : 0 < z.1 := hz.1
    have h := blend_pos hw hu hz.2
    unfold blend at h
    positivity)

theorem kernelJ_cont_w {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun z : ℝ × ℝ => kernelJ z.1 u z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold kernelJ flagj blend
  fun_prop (disch :=
    intro z hz
    have hw : 0 < z.1 := hz.1
    have h := blend_pos hw hu hz.2
    unfold blend at h
    positivity)

theorem flagJ_W {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (fun x => flagJ x u) (∫ v in (0:ℝ)..1, kernelW w u v) w :=
  interval_deriv (F := fun x => kernelJ x u) (D := fun x => kernelW x u)
    hw (kernelJ_cont_w hu) (kernelW_cont hu) (fun _ hx _ hv => kernelW_deriv hx hu hv)

theorem flagJ_euler {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    w*deriv (fun x => flagJ x u) w + u*deriv (flagJ w) u = -3/2*flagJ w u := by
  have cu : ContinuousOn (kernelU w u) (Icc 0 1) :=
    (kernelU_cont hw).comp (f := fun v => (u,v)) (by fun_prop) (fun v hv => ⟨hu,hv⟩)
  have cw : ContinuousOn (kernelW w u) (Icc 0 1) :=
    (kernelW_cont hu).comp (f := fun v => (w,v)) (by fun_prop) (fun v hv => ⟨hw,hv⟩)
  rw [(flagJ_W hw hu).deriv,(flagJ_deriv hw hu).deriv]
  unfold flagJ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((show ContinuousOn (fun v => w*kernelW w u v) (Icc 0 1) from continuousOn_const.mul cw).intervalIntegrable_of_Icc
        zero_le_one) ((show ContinuousOn (fun v => u*kernelU w u v) (Icc 0 1) from continuousOn_const.mul cu).intervalIntegrable_of_Icc zero_le_one)]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have h := blend_pos hw hu hv
  have t := tangent_euler (W := w) (U := u) (t := v^2) (sqrt_pos.mpr h)
    (sqrt_pos.mpr (by positivity : 0 < 3*u/4)) (sq_sqrt h.le) (sq_sqrt (by positivity))
  unfold kernelW kernelJ kernelU flagj blend
  unfold radial blend at t
  linear_combination -t

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
