module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Roots
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform odd bound at level one, without numerical root evaluation. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set
variable {α u v x : ℝ}

theorem cot_lower (hx : x ∈ Ioo 0 (π/2)) :
    1/x - x/2 ≤ cos x/sin x := by
  have h := hx.1
  have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hx.2⟩)
  have hs := sin_pos_of_mem_Ioo (show x ∈ Ioo 0 π from ⟨h,by linarith [hx.2,pi_pos]⟩)
  rw [le_div_iff₀ hs]
  by_cases hp : 0 ≤ 1/x-x/2
  · apply le_trans (mul_le_mul_of_nonneg_left (sin_le h.le) hp)
    rw [show (1/x-x/2)*x = 1-x^2/2 by field_simp]
    exact one_sub_sq_div_two_le_cos
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hs.le).trans hc.le

theorem odd_den (hx : x ∈ Ioo 0 (π/2)) :
    7.315 < (π/2+x)*(π/2+x+cos x/sin x) := by
  have h := hx.1
  have hc : 1.22474 ≤ 3*x/4 + 1/(2*x) := by
    field_simp
    nlinarith [sq_nonneg (x-1.22474*2/3)]
  calc
    _ < π^2/4 + 1 + π*1.22474 := by nlinarith [pi_gt_d6]
    _ ≤ π^2/4 + 1 + π*(3*x/4+1/(2*x)) + x^2/2 := by
      nlinarith [mul_le_mul_of_nonneg_left hc pi_pos.le,sq_nonneg x]
    _ = (π/2+x)*(π/2+x+(1/x-x/2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [cot_lower hx]) (by positivity)

theorem odd_bound (ha : 0 < α) (hv : v ∈ Ioo (π/2) π) (ho : oddEq 3 α v = 0) :
    value 3 α v < 0.3076*α := by
  let x := v-π/2
  have hx : x ∈ Ioo 0 (π/2) := ⟨by unfold x;linarith [hv.1],by unfold x;linarith [hv.2]⟩
  have hs := sin_pos_of_mem_Ioo (show x ∈ Ioo 0 π from ⟨hx.1,by linarith [hx.2,pi_pos]⟩)
  have hv' : 0 < v := by linarith [hv.1,pi_pos]
  have he : 2*α*(v+cos x/sin x) = 3*v := by
    have h₁ : cos v = -sin x := by unfold x;rw [sin_sub_pi_div_two,neg_neg]
    have h₂ : sin v = cos x := by unfold x;rw [cos_sub_pi_div_two]
    rw [oddEq,h₁,h₂] at ho
    field_simp
    linarith
  have hd := odd_den hx
  rw [show π/2+x = v by unfold x;ring] at hd
  have hh := mul_lt_mul_of_pos_left hd ha
  have hb : 7.315*α < 3*v^2/2 := by linarith [congrArg (fun y => y*v) he]
  unfold value
  field_simp
  linarith

theorem even_bound (ha : 0 < α) (ha' : α ≤ 1) (hu : u ∈ Ioo 0 π) (he : evenEq 3 α u = 0) :
    α/3 ≤ value 3 α u := by
  have hα : 2*α < 3 := by linarith
  have ht := leading_even ha hα hu he
  have hf := continuous_adm (h := α/2) (show Continuous (fun _ : ℝ => (1:ℝ)) by fun_prop)
  have hh := ht.2.2.2 _ hf
  have ho (x : ℝ) (hx : x ∈ Icc 0 (α/2)) :
      op (α/2) (evenK 3) (fun _ => 1) x =
        α+α^3/6-3*α^2/4+(2*α-3)*x^2 := by
    have hj : (fun _ : ℝ => (1:ℝ)) = wave 0 0 1 1 := by ext y;simp [wave]
    rw [hj,evenK,reduced_eval (by positivity) (by norm_num) hx]
    simp only [primitive,polynomial]
    ring
  have hq : form (α/2) (evenK 3) (fun _ => 1) (fun _ => 1) =
      (α/2)*(α*(1-α+α^2/3)) := by
    rw [form,integral_interval (by positivity)]
    have hj : (∫ x in (0:ℝ)..α/2, 1 * op (α/2) (evenK 3) (fun _ => 1) x) =
        ∫ x in (0:ℝ)..α/2, wave 0 0 1 1 x * polynomial (α+α^3/6-3*α^2/4) 0 (2*α-3) x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by positivity)]
      intro x hx
      simp [ho x hx,wave,polynomial]
    rw [hj,primitive_eq (by norm_num)]
    unfold primitive polynomial
    ring
  have hn : norm2 (α/2) (fun _ => 1) = α/2 := by
    rw [norm2,integral_interval (by positivity)]
    simp
  rw [hq,hn,mul_comm (value _ _ _)] at hh
  apply le_trans _ (le_of_mul_le_mul_left hh (by positivity))
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha'),mul_nonneg ha.le (sq_nonneg (1-α))]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
