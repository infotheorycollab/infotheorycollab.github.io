module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Parabola
/-! # Uniform Fourier bound for the parabolic perturbation -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

theorem par_spec (ξ : ℝ) : width^2*ξ^3*spec parabola (cyc ξ) =
    4*(sin (width*ξ)-width*ξ*cos (width*ξ)) := by
  let F (x : ℝ) := ((width^2-x^2)*ξ^2+2)*sin (ξ*x) - 2*ξ*x*cos (ξ*x)
  have hd (x : ℝ) : HasDerivAt F (width^2*ξ^3*(cos (ξ*x)*(1-(x/width)^2))) x := by
    have h := hasDerivAt_id' x
    have k := h.const_mul ξ
    convert (((((h.pow 2).const_sub (width^2)).mul_const (ξ^2)).add_const 2).mul k.sin).sub
      ((h.const_mul (2*ξ)).mul k.cos) using 1
    norm_num [width]
    ring
  rw [parabola,spec_interval (by linarith [width_pos]) (by fun_prop),
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
    ((show Continuous (fun x => width^2*ξ^3*(cos (ξ*x)*(1-(x/width)^2))) by
      fun_prop).intervalIntegrable _ _)]
  simp only [F,mul_neg,cos_neg,sin_neg,mul_comm ξ width]
  ring

theorem ripple_pos {t : ℝ} (ht : 0 < t) : (sin t/t-cos t)^2 ≤ 5/4 := by
  rcases le_total 2 t with h|h
  · have he : (sin t/t-cos t)^2+(cos t/t+sin t)^2 = (1/t)^2+1 := by
      linear_combination ((1/t)^2+1) * sin_sq_add_cos_sq t
    have hl : 1/t ≤ 1/2 := by gcongr
    nlinarith [sq_nonneg (cos t/t+sin t),show (0:ℝ) ≤ 1/t by positivity]
  have h₁ : 0 ≤ sin t/t := div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [pi_gt_d2])) ht.le
  have h₂ : sin t/t - cos t ≤ 11/10 := by
    rcases le_total t (π/2) with h'|h'
    · have hk := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h'
      linarith [(div_le_one ht).mpr (Real.sin_le ht.le)]
    have he := abs_cos_sub_cos_le t (π/2)
    rw [cos_pi_div_two,sub_zero,abs_of_nonneg (sub_nonneg.mpr h')] at he
    have hs : sin t/t ≤ 13/20 := (div_le_iff₀ ht).mpr (by linarith [sin_le_one t,pi_gt_d2])
    linarith [(abs_le.mp he).1,pi_gt_d2]
  have h₃ : -11/10 ≤ sin t/t - cos t := by linarith [cos_le_one t]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]

theorem ripple (t : ℝ) : (sin t/t-cos t)^2 ≤ 5/4 := by
  rcases lt_trichotomy 0 t with h|h|h
  · exact ripple_pos h
  · subst t
    norm_num
  simpa using ripple_pos (neg_pos.mpr h)

theorem par_kernel : Kernel (acor parabola) (power parabola) :=
  acor_kernel par_cont par_compact

theorem par_cap (ξ : ℝ) :
    (1-ξ^2)^2 * power parabola (cyc ξ) ≤ 20/width^2 := by
  rcases le_total (ξ^2) 1 with h|h
  · have he := par_kernel.toPair.bound (cyc ξ)
    simp only [Real.norm_eq_abs,abs_of_nonneg (acor_positive par_pos _),
      abs_of_nonneg (show 0 ≤ power parabola (cyc ξ) from sq_nonneg _),
      acor_mass par_int,par_mass] at he
    apply (mul_le_of_le_one_left (show 0 ≤ power parabola (cyc ξ) from sq_nonneg _)
      (show (1-ξ^2)^2 ≤ 1 by nlinarith [sq_nonneg ξ])).trans
    exact he.trans (by norm_num [width])
  have hn : ξ ≠ 0 := by intro he;subst ξ;norm_num at h
  have hw := width_pos
  have he : ξ^2 * spec parabola (cyc ξ) =
      4/width * (sin (width*ξ)/(width*ξ) - cos (width*ξ)) := by
    field_simp
    rw [mul_comm ξ width]
    linarith only [par_spec ξ]
  rw [power_spec par_even]
  apply (mul_le_mul_of_nonneg_right
    (show (1-ξ^2)^2 ≤ (ξ^2)^2 by nlinarith) (sq_nonneg _)).trans
  rw [← mul_pow,he,mul_pow]
  apply (mul_le_mul_of_nonneg_left (ripple _) (sq_nonneg _)).trans
  norm_num [width]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
