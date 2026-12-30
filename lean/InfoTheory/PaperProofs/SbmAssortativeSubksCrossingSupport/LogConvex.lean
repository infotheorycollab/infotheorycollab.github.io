import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Integral
import Mathlib.Tactic.LinearCombination

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

lemma inv_mix {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    1/(a*x+b*y) < a/x + b/y := by
  have hp : 0 < a*x+b*y := by positivity
  rw [div_lt_iff₀ hp]
  have he : (a/x + b/y)*(a*x+b*y) = (a+b)^2 + a*b*(x-y)^2/(x*y) := by
    field_simp
    ring
  rw [he,hab,one_pow]
  exact lt_add_of_pos_right _ (by have := sub_ne_zero.mpr hne; positivity)

lemma weight_lt {x y a b v : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) (hne : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hv : v ∈ Ioo (0:ℝ) 1) :
    weight (a*x+b*y) v < a * weight x v + b * weight y v := by
  have eq (z : ℝ) : weight z v = (1-v)/(1+z*v) := by
    unfold weight
    split
    · next h =>
      rw [h,neg_one_mul,← sub_eq_add_neg,div_self (sub_pos.mpr hv.2).ne']
    · rfl
  have pos (z : ℝ) (h : -1 ≤ z) : 0 < 1+z*v := by
    linarith [mul_le_mul_of_nonneg_right h hv.1.le,hv.2]
  have hn : 1+x*v ≠ 1+y*v := fun e ↦ hne (mul_right_cancel₀ hv.1.ne' (add_left_cancel e))
  have h := mul_lt_mul_of_pos_left (inv_mix (pos x hx) (pos y hy) hn ha hb hab)
    (sub_pos.mpr hv.2)
  rw [eq,eq,eq,show 1+(a*x+b*y)*v = a*(1+x*v)+b*(1+y*v) by linarith]
  convert h using 1 <;> ring

lemma weight_nonneg (y : ℝ) (hy : -1 ≤ y) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ weight y v := by
  unfold weight
  split
  · exact zero_le_one
  · next h =>
    exact div_nonneg (sub_nonneg.mpr hv.2)
      (denom_pos (lt_of_le_of_ne hy (Ne.symm h)) hv).le

theorem rem_strict : StrictConvexOn ℝ (Ici (-1:ℝ)) remLog := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy hn a b ha hb hab
  change -1 ≤ x at hx
  change -1 ≤ y at hy
  have hz : -1 < a*x+b*y := by
    rcases hx.eq_or_lt with h|h
    · have h' := lt_of_le_of_ne hy (h.symm ▸ hn : -1 ≠ y)
      nlinarith
    nlinarith
  simp only [smul_eq_mul,remLog]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((weight_int hx).const_mul a) ((weight_int hy).const_mul b)]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (weight_cont hz.le) (((weight_cont hx).const_mul a).add ((weight_cont hy).const_mul b))
  · intro v hv
    rcases hv.2.eq_or_lt with h|h
    · rw [h,weight,if_neg hz.ne',sub_self,zero_div]
      exact add_nonneg (mul_nonneg ha.le (weight_nonneg x hx _ (by simp)))
        (mul_nonneg hb.le (weight_nonneg y hy _ (by simp)))
    exact (weight_lt hx hy hn ha hb hab ⟨hv.1,h⟩).le
  exact ⟨1/2,by norm_num,weight_lt hx hy hn ha hb hab (by norm_num)⟩

theorem rem_pos {y : ℝ} (hy : -1 ≤ y) : 0 < remLog y := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ ↦ 0) zero_lt_one continuousOn_const (weight_cont hy)
    (fun v hv ↦ weight_nonneg y hy v ⟨hv.1.le,hv.2⟩) ⟨0,by simp,by simp [weight]⟩
  simpa [remLog] using h

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
