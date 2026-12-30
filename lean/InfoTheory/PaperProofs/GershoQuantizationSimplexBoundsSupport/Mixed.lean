import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Global

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real Set Filter MeasureTheory

noncomputable def secondR (r c : ℝ) :=
  slopeR r c/(2*r^2) + (1/r^2+1/(r+c)^2)/(4*r^2)
noncomputable def mixedR (r c : ℝ) := 1/(4*c*r*(r+c)^2)
noncomputable def joint (r c t : ℝ) :=
  t * (slopeR r c * unsignedU r c t +
    radial r c * ((1-t)*secondR r c + 3/4*mixedR r c))

theorem slopeR_deriv {r : ℝ → ℝ} {s c t : ℝ} (hr : 0 < r s) (hc : 0 < c)
    (dr : HasDerivAt r (t/(2*r s)) s) :
    HasDerivAt (fun y => slopeR (r y) c) (-t*secondR (r s) c) s := by
  have one := hasDerivAt_const s (1:ℝ)
  have h := ((one.div dr hr.ne').add (one.div (dr.add_const c) (by positivity))).div
    (dr.const_mul 2) (by positivity)
  convert h using 1
  · rfl
  · simp only [Pi.add_apply,Pi.div_apply,secondR,slopeR]
    field_simp
    ring

theorem slopeR_swap_deriv {r : ℝ → ℝ} {s c t : ℝ} (hr : 0 < r s) (hc : 0 < c)
    (dr : HasDerivAt r (t/(2*r s)) s) :
    HasDerivAt (fun y => slopeR c (r y)) (-t*mixedR (r s) c) s := by
  have one := hasDerivAt_const s (1:ℝ)
  have h := ((one.div (dr.const_add c) (by positivity)).const_add (1/c)).div_const (2*c)
  convert h using 1
  · rfl
  · simp only [mixedR]
    field_simp
    ring

theorem joint_deriv {r : ℝ → ℝ} {s c t : ℝ} (hr : 0 < r s) (hc : 0 < c)
    (dr : HasDerivAt r (t/(2*r s)) s) :
    HasDerivAt (fun y => -unsignedU (r y) c t) (joint (r s) c t) s := by
  have dc : HasDerivAt (fun _ : ℝ => c) (0/(2*c)) s := by simpa using hasDerivAt_const s c
  have df := radial_differential hr hc dr dc
  have ds := ((slopeR_deriv hr hc dr).const_mul (1-t)).add
    ((slopeR_swap_deriv hr hc dr).const_mul (3/4))
  convert (df.mul ds).neg using 1
  · rfl
  · simp only [Pi.add_apply,joint,unsignedU]
    ring

theorem joint_positive {r c t : ℝ} (hr : 0 < r) (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ 1) :
    0 < joint r c t := by
  have h := sub_nonneg.mpr ht'
  unfold joint secondR mixedR unsignedU slopeR radial
  positivity

noncomputable def kernelM (w u v : ℝ) :=
  joint (√(blend w u v)) (√(3*u/4)) (v^2)

theorem kernelM_deriv {w u v : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun y => kernelU y u v) (kernelM w u v) w := by
  have h := blend_pos hw hu hv
  apply joint_deriv (r := fun y => √(blend y u v)) (c := √(3*u/4))
    (t := v^2) (sqrt_pos.mpr h) (by positivity)
  refine HasDerivAt.sqrt (f := fun y => blend y u v) ?_ h.ne'
  convert ((((hasDerivAt_id' w).sub_const u).mul_const (v^2)).const_add u) using 1
  <;> norm_num [blend]

set_option maxHeartbeats 800000 in
theorem kernelM_cont {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun z : ℝ × ℝ => kernelM z.1 u z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold kernelM joint secondR mixedR unsignedU radial slopeR blend
  fun_prop (disch :=
    intro z hz
    have hw : 0 < z.1 := hz.1
    have h := blend_pos hw hu hz.2
    unfold blend at h
    positivity)

theorem kernelU_cont_w {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun z : ℝ × ℝ => kernelU z.1 u z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold kernelU unsignedU radial slopeR blend
  fun_prop (disch :=
    intro z hz
    have hw : 0 < z.1 := hz.1
    have h := blend_pos hw hu hz.2
    unfold blend at h
    positivity)

theorem mixed_flagJ {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (fun x => deriv (flagJ x) u) (∫ v in (0:ℝ)..1, kernelM w u v) w := by
  have h := interval_deriv (F := fun x => kernelU x u) (D := fun x => kernelM x u)
    hw (kernelU_cont_w hu) (kernelM_cont hu) (fun _ hx _ hv => kernelM_deriv hx hu hv)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with x hx
  exact (flagJ_deriv hx hu).deriv

theorem positive_mixed {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    0 < deriv (fun x => deriv (scalarH x) u) w := by
  have hpos (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) : 0 < kernelM w u v :=
    joint_positive (sqrt_pos.mpr (blend_pos hw hu (Ioc_subset_Icc_self hv)))
      (by positivity) (sq_pos_of_pos hv.1) (by nlinarith [hv.1,hv.2])
  have hc : ContinuousOn (kernelM w u) (Icc 0 1) :=
    (kernelM_cont hu).comp (f := fun v => (w,v)) (by fun_prop) (fun v hv => ⟨hw,hv⟩)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) zero_lt_one continuousOn_const hc (fun v hv => (hpos v hv).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,hpos _ (right_mem_Ioc.mpr zero_lt_one)⟩
  simp only [intervalIntegral.integral_zero] at h
  have eq : HasDerivAt (fun x => deriv (scalarH x) u)
      (simplexTau * ∫ v in (0:ℝ)..1, kernelM w u v) w := by
    apply (((mixed_flagJ hw hu).const_mul simplexTau).const_add (17/16)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hw] with x hx
    exact H_deriv hx hu
  rw [eq.deriv]
  exact mul_pos (by unfold simplexTau; linarith [tau_tight.1]) h

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
