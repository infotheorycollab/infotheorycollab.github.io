import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Signs

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

noncomputable def scalarF (w u : ℝ) := 3/4*w + 9/16*u - 5/2 + simplexTau*flagj w u

noncomputable def scalarC (w u : ℝ) :=
  deriv (fun x => scalarH x u) w - deriv (scalarF w) u -
    (w-u)*deriv (fun x => deriv (scalarH x) u) w

theorem smallW {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (fun y => flagj y u)
      (-(flagj w u*slopeR (√w) (√(3*u/4)))) w := by
  have h := kernelW_deriv hw hu (right_mem_Icc.mpr zero_le_one)
  simpa [kernelJ,kernelW,blend] using h

theorem smallU {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (flagj w) (-unsignedU (√w) (√(3*u/4)) 1) u := by
  have h := kernelJ_deriv hw hu (right_mem_Icc.mpr zero_le_one)
  simpa [kernelJ,kernelU,blend] using h

theorem small_euler {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    w*deriv (fun x => flagj x u) w + u*deriv (flagj w) u = -3/2*flagj w u := by
  have t := tangent_euler (W := w) (U := u) (t := 1) (sqrt_pos.mpr hw)
    (sqrt_pos.mpr (by positivity : 0 < 3*u/4)) (by simp [sq_sqrt hw.le]) (sq_sqrt (by positivity))
  rw [(smallW hw hu).deriv,(smallU hw hu).deriv]
  unfold radial at t
  unfold flagj
  linear_combination -t

theorem derivative_identity {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (flagj w) u = deriv (flagJ w) u - 2 * deriv (fun y => flagJ y u) w +
      2*(w-u)*deriv (fun y => deriv (flagJ y) u) w := by
  have hu' := (mixed_flagJ hw hu).differentiableAt.hasDerivAt
  have hw' := (flagJ_W hw hu).differentiableAt.hasDerivAt
  have hj := (smallW hw hu).differentiableAt.hasDerivAt
  have h := hasDerivAt_id' w
  have eq := (((h.sub_const u).const_mul (2*u)).mul hu')
  have eq' := ((((h.const_mul 2).const_sub (3*u)).mul hw').sub (h.mul hj))
  have he := eq.unique (eq'.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hw] with x hx
    change 2*u*(x-u)*deriv (flagJ x) u = (3*u-2*x)*flagJ x u - x*flagj x u
    linear_combination 2*(x-u) * flagJ_euler hx hu - x * flagJ_ode hx hu))
  apply mul_left_cancel₀ hu.ne'
  linear_combination -he + flagJ_euler hw hu + (1/2)*flagJ_ode hw hu + small_euler hw hu

theorem F_deriv {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (scalarF w) u = 9/16 + simplexTau*deriv (flagj w) u := by
  have k := (((((hasDerivAt_id' u).const_mul (9/16)).const_add (3/4*w)).sub_const
    (5/2))).add ((smallU hw hu).differentiableAt.hasDerivAt.const_mul simplexTau)
  rw [mul_one] at k
  exact k.deriv

theorem H_W {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (fun x => scalarH x u) w = 1/4 + simplexTau*deriv (fun x => flagJ x u) w := by
  have k := ((((hasDerivAt_id' w).div_const 4).add_const (17*u/16)).sub_const
    (5/2)).add ((flagJ_W hw hu).differentiableAt.hasDerivAt.const_mul simplexTau)
  exact k.deriv

theorem H_mixed {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (fun x => deriv (scalarH x) u) w =
      simplexTau*deriv (fun x => deriv (flagJ x) u) w := by
  apply HasDerivAt.deriv
  apply (((mixed_flagJ hw hu).differentiableAt.hasDerivAt.const_mul simplexTau).const_add
    (17/16)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hw] with y hy
  exact H_deriv hy hu

theorem scalarC_identity {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    scalarC w u = (deriv (scalarH w) u - 3*deriv (scalarF w) u)/2 := by
  unfold scalarC
  rw [H_W hw hu, F_deriv hw hu, H_mixed hw hu, H_deriv hw hu, derivative_identity hw hu]
  ring

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
