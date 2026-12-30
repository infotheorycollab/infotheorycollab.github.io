import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.LogConvex

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

def domain (q : ℕ) := Icc (-1 / (q - 1 : ℝ)) 1

variable {q : ℕ} (hq : 2 ≤ q)
include hq

lemma q_gt : 1 < (q : ℝ) := by exact_mod_cast hq

lemma domain_iff {x : ℝ} : x ∈ domain q ↔ -1 ≤ ((q:ℝ)-1)*x ∧ -1 ≤ -x := by
  rw [domain,mem_Icc,div_le_iff₀ (sub_pos.mpr (q_gt hq)),mul_comm]
  exact and_congr_right fun _ ↦ by constructor <;> intro <;> linarith

lemma H_split {x : ℝ} (hx : x ∈ domain q) :
    H q x = (((q:ℝ)-1)^2 * remLog (((q:ℝ)-1)*x) + ((q:ℝ)-1)*remLog (-x)) / q := by
  have hq' := q_gt hq
  have hq0 : (q:ℝ) ≠ 0 := by linarith
  by_cases hz : x = 0
  · subst x; simp only [H_zero,mul_zero,neg_zero,rem_zero]; field_simp; ring
  obtain ⟨h₁,h₂⟩ := (domain_iff hq).mp hx
  rw [H,if_neg hz,F,div_right_comm,div_left_inj' hq0,div_eq_iff (pow_ne_zero 2 hz)]
  rw [sub_eq_add_neg (1:ℝ) x]
  linear_combination -rem_identity h₁ - ((q:ℝ)-1) * rem_identity h₂

theorem H_pos {x : ℝ} (hx : x ∈ domain q) : 0 < H q x := by
  have ha := sub_pos.mpr (q_gt hq)
  have hq0 := zero_lt_one.trans (q_gt hq)
  rw [H_split hq hx]
  obtain ⟨h₁,h₂⟩ := (domain_iff hq).mp hx
  exact div_pos (add_pos (mul_pos (by positivity) (rem_pos h₁))
    (mul_pos ha (rem_pos h₂))) hq0

theorem H_strict : StrictConvexOn ℝ (domain q) (H q) := by
  have hd : Convex ℝ (domain q) := convex_Icc _ _
  refine ⟨hd,?_⟩
  intro x hx y hy hn a b ha hb hab
  have hz := hd hx hy ha.le hb.le hab
  rw [H_split hq hz,H_split hq hx,H_split hq hy]
  obtain ⟨h₁,h₂⟩ := (domain_iff hq).mp hx
  obtain ⟨h₃,h₄⟩ := (domain_iff hq).mp hy
  have hq0 := zero_lt_one.trans (q_gt hq)
  have h := sub_pos.mpr (q_gt hq)
  have h₅ := rem_strict.2 h₁ h₃ (fun he ↦ hn (mul_left_cancel₀ h.ne' he)) ha hb hab
  have h₆ := rem_strict.2 h₂ h₄ (fun he ↦ hn (neg_injective he)) ha hb hab
  simp only [smul_eq_mul] at h₅ h₆ ⊢
  rw [show ((q:ℝ)-1)*(a*x+b*y) = a*(((q:ℝ)-1)*x)+b*(((q:ℝ)-1)*y) by ring,
    show -(a*x+b*y) = a*(-x)+b*(-y) by ring]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right hq0]
  linarith [mul_lt_mul_of_pos_left h₅ (pow_pos h 2),mul_lt_mul_of_pos_left h₆ h]

theorem H_one : H q 1 = Real.log q := by
  have hq' := zero_lt_one.trans (q_gt hq)
  simp [H,F,show 1 + ((q:ℝ)-1) = q by ring,mul_div_cancel_left₀ _ hq'.ne']

theorem H_left : H q (-1/((q:ℝ)-1)) =
    ((q:ℝ)-1)^2 * Real.log (q / ((q:ℝ)-1)) := by
  have h := sub_pos.mpr (q_gt hq)
  have hq0 := zero_lt_one.trans (q_gt hq)
  rw [H,if_neg (div_ne_zero (by norm_num) h.ne'),F,
    show 1+((q:ℝ)-1)*(-1/((q:ℝ)-1)) = 0 by field_simp; ring,
    show 1-(-1/((q:ℝ)-1)) = q/((q:ℝ)-1) by field_simp; ring]
  field_simp
  <;> ring

theorem H_chord {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    H q x ≤ (1-x)*((q:ℝ)-1)/2 + x * Real.log q := by
  have hl : -1/((q:ℝ)-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sub_pos.mpr (q_gt hq)).le
  have ht := (H_strict hq).convexOn.2 (x := 0) (y := 1)
    ⟨hl,zero_le_one⟩ ⟨hl.trans zero_le_one,le_rfl⟩ (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simpa [H_one hq,mul_div_assoc] using ht

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
