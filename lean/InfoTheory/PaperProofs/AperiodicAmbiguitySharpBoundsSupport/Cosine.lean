module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Exterior

/-! A fixed-angle test giving the sharp two-term large-K expansion
without differentiating the free-boundary equations. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set MeasureTheory
variable {x α β : ℝ}

def width0 (x : ℝ) := π*x/2
def cosine0 (x t : ℝ) := cos (2/x*t)
def shift0 (x : ℝ) := 2+π/2*x+(2-3*π^2/16)*x^2+x^3
def const0 (x b : ℝ) := -b*π*x^2/4+b*x+π^2*x^3/8-x^3-2*x

theorem half_phase (hx : 0 < x) : 2/x*(width0 x/2) = π/2 := by
  unfold width0
  field_simp

theorem cosine0_eq (x : ℝ) : cosine0 x = wave 1 0 0 (2/x) := by
  ext y
  simp [cosine0,wave]

theorem width0_pos (hx : 0 < x) : 0 < width0 x := by unfold width0;positivity

theorem cos_action (hx : 0 < x) (b : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (width0 x/2)) :
    op (width0 x/2) (evenK b) (cosine0 x) t =
      b*x^2/2 * cosine0 x t + const0 x b + 2*x*t^2 := by
  have hp := width0_pos hx
  rw [cosine0_eq,evenK,reduced_eval (by positivity) (by positivity) ht]
  simp only [primitive,polynomial,wave,half_phase hx,sin_pi_div_two,cos_pi_div_two,mul_zero,
    sin_zero,cos_zero,zero_mul,zero_add,add_zero,one_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_div]
  unfold width0 const0
  field_simp
  ring

theorem cos_norm (hx : 0 < x) : norm2 (width0 x/2) (cosine0 x) = width0 x/4 := by
  have hp := width0_pos hx
  have hq (t) : cosine0 x t^2 = wave (1/2) 0 (1/2) (4/x) t * polynomial 1 0 0 t := by
    simp only [cosine0,wave,polynomial,show 4/x*t = 2*(2/x*t) by ring,cos_two_mul]
    ring
  rw [norm2,integral_interval (by positivity)]
  simp_rw [hq]
  rw [primitive_eq (by positivity)]
  have he : 4/x*(width0 x/2) = π := by unfold width0;field_simp; norm_num
  simp [primitive,polynomial,he]
  unfold width0
  field_simp
  ring

theorem cos_energy (hx : 0 < x) (b : ℝ) :
    form (width0 x/2) (evenK b) (cosine0 x) (cosine0 x) -
      x^2 * norm2 (width0 x/2) (cosine0 x) =
      -b*π*x^3/16+b*x^2/2+π^2*x^4/8-π*x^3/8-x^4-x^2 := by
  have hp := width0_pos hx
  have hc : Continuous (cosine0 x) := by unfold cosine0;fun_prop
  have hi := (continuous_adm (h := width0 x/2) hc).sq
  have hj : Integrable (fun t => wave 1 0 0 (2/x) t * polynomial (const0 x b) 0 (2*x) t)
      (cm (width0 x/2)) :=
    (continuous_adm (show Continuous (fun t => wave 1 0 0 (2/x) t *
      polynomial (const0 x b) 0 (2*x) t) by unfold wave polynomial;fun_prop)).int
  have he : form (width0 x/2) (evenK b) (cosine0 x) (cosine0 x) =
      b*x^2/2 * norm2 (width0 x/2) (cosine0 x) +
       ∫ t, wave 1 0 0 (2/x) t * polynomial (const0 x b) 0 (2*x) t ∂cm (width0 x/2) := by
    rw [form,norm2,← integral_const_mul,← integral_add (hi.const_mul _) hj]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [cos_action hx b ht,cosine0_eq,polynomial]
    ring
  rw [he,cos_norm hx,integral_interval (by positivity),primitive_eq (by positivity)]
  simp only [primitive,polynomial,half_phase hx,sin_pi_div_two,cos_pi_div_two,mul_zero,
    sin_zero,cos_zero,zero_mul,zero_add,add_zero,one_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_div]
  unfold width0 const0
  field_simp
  ring

theorem cos_lower (hx : 0 < x) (hx' : x ≤ 1) :
    x^2 * norm2 (width0 x/2) (cosine0 x) ≤
      form (width0 x/2) (evenK (shift0 x)) (cosine0 x) (cosine0 x) := by
  rw [← sub_nonneg,cos_energy hx,shift0]
  have h₁ : 0 < 128+3*π^3-16*π*x-32*π := by
    nlinarith [pi_lt_four, mul_le_mul_of_nonneg_left hx' pi_pos.le,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le 3]
  exact (show 0 ≤ (128+3*π^3-16*π*x-32*π)*x^5/256 by positivity).trans_eq (by ring)

theorem mirrored_form {f : ℝ → ℝ} (hβ : 0 < β) (hf : Continuous f) (b : ℝ) :
    form β (fullK b) (mirror β f) (mirror β f) = 2*form (β/2) (evenK b) f f ∧
    norm2 β (mirror β f) = 2*norm2 (β/2) f := by
  have hg := continuous_adm (h := β) (show Continuous (mirror β f) by unfold mirror;fun_prop)
  constructor
  · rw [form,(slices hβ ((full_kernel b).outer hg.int hg.int)).2.2,form,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hh := (parity_op hβ hg b hy.1).1
    have he : op (β/2) (evenK b) (plus β (mirror β f)) y = 2*op (β/2) (evenK b) f y := by
      rw [op,op,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      rw [(mirror_plus hz.1 _ _).1,mul_assoc]
    rw [he,plus] at hh
    rw [show mirror β f (β/2+y) = f y by simp [mirror,abs_of_nonneg hy.1],
      show mirror β f (β/2-y) = f y by simp [mirror,show β/2-y-β/2 = -y by ring,abs_of_nonneg hy.1],
      ← mul_add,← hh]
    ring
  · rw [norm2,(slices hβ hg.sq).2.2,norm2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp [mirror,show β/2-y-β/2 = -y by ring,abs_of_nonneg hy.1,two_mul]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
