module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Forms

/-! Explicit trigonometric polynomial antiderivatives for the two parity blocks. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

def wave (r s t w x : ℝ) := r*cos (w*x) + s*sin (w*x) + t
def polynomial (a b c x : ℝ) := a+b*x+c*x^2
def primitive (r s t w a b c x : ℝ) :=
  ((w^2*polynomial a b c x-2*c)*(r*sin (w*x)-s*cos (w*x))+
    w*(b+2*c*x)*(r*cos (w*x)+s*sin (w*x)))/w^3 + t*(a*x+b*x^2/2+c*x^3/3)

theorem primitive_eq {w : ℝ} (hw : 0 < w) (l u r s t a b c : ℝ) :
    (∫ x in l..u, wave r s t w x * polynomial a b c x) =
    primitive r s t w a b c u - primitive r s t w a b c l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((show Continuous (fun x => wave r s t w x * polynomial a b c x) by
      unfold wave polynomial;fun_prop).intervalIntegrable _ _)
  intro x _
  have hi := hasDerivAt_id' x
  have hwx := hi.const_mul w
  have hp := (((hi.const_mul b).const_add a).add ((hi.pow 2).const_mul c))
  have hh := ((((hp.const_mul (w^2)).sub_const (2*c)).mul
    ((hwx.sin.const_mul r).sub (hwx.cos.const_mul s))).add
    ((((hi.const_mul (2*c)).const_add b).const_mul w).mul
    ((hwx.cos.const_mul r).add (hwx.sin.const_mul s)))).div_const (w^3)
  have ht := (((hi.const_mul a).add (((hi.pow 2).const_mul b).div_const 2)).add
    (((hi.pow 3).const_mul c).div_const 3)).const_mul t
  convert hh.add ht using 1
  · rfl
  unfold wave polynomial
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  field_simp
  ring

def bridge (h x y : ℝ) := |x-h/2|+|y-h/2|-|x-y|
def arch (h w x : ℝ) := cos (w*(h/2-|x-h/2|))

theorem bridge_kernel (h : ℝ) : Kernel (bridge h) :=
  ⟨by unfold bridge;fun_prop,fun x y => by unfold bridge;rw [abs_sub_comm x y,add_comm]⟩

theorem bridge_nonneg (h x y : ℝ) : 0 ≤ bridge h x y := by
  unfold bridge
  rw [abs_sub_comm y]
  exact sub_nonneg.mpr (abs_sub_le _ _ _)

theorem arch_pos {h w x : ℝ} (_hh : 0 < h) (hw : 0 < w) (hu : w*h < π)
    (hx : x ∈ Icc 0 h) : 0 < arch h w x := by
  have ha : |x-h/2| ≤ h/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply cos_pos_of_mem_Ioo
  constructor
  · exact lt_of_lt_of_le (by linarith [pi_pos] : -(π/2) < 0)
      (mul_nonneg hw.le (sub_nonneg.mpr ha))
  · nlinarith [mul_nonneg hw.le (abs_nonneg (x-h/2))]

theorem arch_left {h w x : ℝ} (hh : 0 < h) (hw : 0 < w) (hx : x ∈ Icc 0 (h/2)) :
    op h (bridge h) (arch h w) x = 2/w^2*(arch h w x-cos (w*(h/2))) := by
  have hc : Continuous (fun y => arch h w y * bridge h x y) := by
    unfold bridge arch; fun_prop
  rw [op,integral_interval hh,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (h/2)) (hc.intervalIntegrable (h/2) h),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (h/2))]
  have hl : (∫ y in (0 : ℝ)..x, arch h w y * bridge h x y) =
      ∫ y in (0 : ℝ)..x, wave 1 0 0 w y * polynomial (h-2*x) 0 0 y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro y hy
    simp only [bridge,arch,wave,polynomial,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hx.2)),abs_of_nonneg (sub_nonneg.mpr hy.2)]
    ring_nf
  have hm : (∫ y in x..(h/2), arch h w y * bridge h x y) =
      ∫ y in x..(h/2), wave 1 0 0 w y * polynomial h (-2) 0 y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro y hy
    simp only [bridge,arch,wave,polynomial,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr hy.2),abs_of_nonpos (sub_nonpos.mpr hy.1)]
    ring_nf
  have hr : (∫ y in (h/2)..h, arch h w y * bridge h x y) = 0 := by
    rw [← intervalIntegral.integral_zero (a := h/2) (b := h)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith : h/2 ≤ h)] at hy
    dsimp only
    rw [bridge,abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonneg (sub_nonneg.mpr hy.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    ring
  rw [hl,hm,hr,primitive_eq hw,primitive_eq hw]
  simp only [primitive,polynomial,arch,abs_of_nonpos (sub_nonpos.mpr hx.2),mul_zero,sin_zero,cos_zero]
  field_simp
  ring_nf

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
