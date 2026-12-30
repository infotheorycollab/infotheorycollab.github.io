module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Maximum

/-! Direct substitution of both parity modes, with their scalar residuals.
The width is α and the centered half interval is [0,α/2]. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

variable {h w b α u : ℝ}

theorem reduced_eval (hh : 0 < h) (hw : 0 < w) {x : ℝ} (hx : x ∈ Icc 0 h)
    (b d a p q r s t : ℝ) :
    op h (reduced b d (polynomial a p q)) (wave r s t w) x =
      primitive r s t w (a+polynomial a p q x-b*x) (p+b-d*x) q x -
      primitive r s t w (a+polynomial a p q x-b*x) (p+b-d*x) q 0 +
      (primitive r s t w (a+polynomial a p q x+b*x) (p-b-d*x) q h -
       primitive r s t w (a+polynomial a p q x+b*x) (p-b-d*x) q x) := by
  have hc : Continuous (fun y => wave r s t w y * reduced b d (polynomial a p q) x y) :=
    by unfold wave reduced polynomial;fun_prop
  rw [op,integral_interval hh,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x h),← primitive_eq hw,← primitive_eq hw]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro y hy
    simp only [reduced,polynomial,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    ring
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro y hy
    simp only [reduced,polynomial,abs_of_nonpos (sub_nonpos.mpr hy.1)]
    ring

def evenK (b : ℝ) := reduced b 0 (polynomial (b-2) (-b) 4)
def oddK (b : ℝ) := reduced b 8 (polynomial 0 b 0)
def offset (b α u : ℝ) := 2*α*sin u/(u*(b-2*α))
def evenW (b α u : ℝ) := wave 1 0 (offset b α u) (2*u/α)
def oddW (α u : ℝ) := wave 0 1 0 (2*u/α)
def value (b α u : ℝ) := b*α^2/(2*u^2)
def coeff (b α : ℝ) := 2*(b-2)*b/α - b^2 + 2*b*α - 4*α^2/3
def evenEq (b α u : ℝ) :=
  -(b-2*α)^2*cos u+(u*coeff b α - 4*α*(b-α)/u)*sin u
def oddEq (b α u : ℝ) := (b-2*α)*u*cos u+2*α*sin u

theorem phase_end (ha : 0 < α) (u : ℝ) : 2*u/α*(α/2) = u := by field_simp

set_option maxHeartbeats 800000 in
theorem even_residual (ha : 0 < α) (hb : 2*α < b) (hu : 0 < u)
    {x : ℝ} (hx : x ∈ Icc 0 (α/2)) :
    op (α/2) (evenK b) (evenW b α u) x =
      value b α u * evenW b α u x + α^2/(2*u^2*(b-2*α))*evenEq b α u := by
  unfold evenK evenW
  rw [reduced_eval (by positivity) (by positivity) hx]
  simp only [primitive, polynomial,wave,phase_end ha,mul_zero,sin_zero,cos_zero,
    zero_mul,zero_add,add_zero,one_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_div]
  unfold offset value evenEq coeff
  have hd : 0 < b-2*α := by linarith
  field_simp
  ring

theorem odd_residual (ha : 0 < α) (hu : 0 < u) {x : ℝ} (hx : x ∈ Icc 0 (α/2)) (b : ℝ) :
    op (α/2) (oddK b) (oddW α u) x =
      value b α u * oddW α u x - x*α/u^2 * oddEq b α u := by
  unfold oddK oddW
  rw [reduced_eval (by positivity) (by positivity) hx]
  simp only [primitive, polynomial,wave,phase_end ha,mul_zero,sin_zero,cos_zero,
    zero_mul,zero_add,add_zero,one_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_div]
  unfold value oddEq
  field_simp
  ring

theorem wave_mass (ha : 0 < α) (hu : 0 < u) (r s t : ℝ) :
    (∫ x, wave r s t (2*u/α) x ∂cm (α/2)) =
      α/2*(r*sin u/u + s*(1-cos u)/u + t) := by
  rw [integral_interval (by positivity)]
  have he (x) : wave r s t (2*u/α) x =
      wave r s t (2*u/α) x * polynomial 1 0 0 x := by simp [polynomial]
  conv_lhs => arg 1;ext x;rw [he]
  rw [primitive_eq (by positivity)]
  simp [primitive, polynomial,phase_end ha]
  field_simp
  ring

theorem leading_even (ha : 0 < α) (hb : 2*α < b) (hu : u ∈ Ioo 0 π)
    (he : evenEq b α u = 0) :
    Top (α/2) (evenK b) (value b α u) (evenW b α u) := by
  rw [show value b α u = 2*b/(2*u/α)^2 by unfold value;field_simp]
  have hu' := hu.1
  refine leading (by positivity) (by positivity) (by rw [phase_end ha];exact hu.2)
    (by linarith) le_rfl (by unfold polynomial;fun_prop)
    (continuous_adm (by unfold evenW wave;fun_prop)) ?_ ?_
  · unfold evenW
    rw [wave_mass ha hu']
    have hs := sin_pos_of_mem_Ioo hu
    have hd : 0 < b-2*α := by linarith
    simp only [offset, zero_mul,zero_div,add_zero]
    positivity
  intro x hx
  erw [even_residual ha hb hu' hx,he,mul_zero,add_zero,value]
  field_simp

theorem leading_odd (ha : 0 < α) (hb : 2*α < b) (hu : u ∈ Ioo 0 π)
    (he : oddEq b α u = 0) :
    Top (α/2) (oddK b) (value b α u) (oddW α u) := by
  rw [show value b α u = 2*b/(2*u/α)^2 by unfold value;field_simp]
  have hu' := hu.1
  refine leading (by positivity) (by positivity) (by rw [phase_end ha];exact hu.2)
    (by linarith) (by norm_num) (by unfold polynomial;fun_prop)
    (continuous_adm (by unfold oddW wave;fun_prop)) ?_ ?_
  · unfold oddW
    rw [wave_mass ha hu']
    have hs : 0 < 1 - cos u := sub_pos.mpr (by simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) (Ioo_subset_Icc_self hu) hu')
    simp only [zero_mul,zero_div,zero_add,add_zero]
    positivity
  intro x hx
  erw [odd_residual ha hu' hx,he,mul_zero,sub_zero,value]
  field_simp

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
