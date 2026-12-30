import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Curvature

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

variable {q : ℕ} {c t x : ℝ}

lemma edge_integral (hq : 3 ≤ q) (hc : 0 ≤ c) (hc' : c ≤ cSym q)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (1+c*q)*(1-t+q*t)*H q (t*x) < (q+c*q*(1-t+q*t))*H q x := by
  let A := (1+c*q)*(1-t+q*t)
  let B := q+c*q*(1-t+q*t)
  have hp := sub_pos.mpr ht.2
  have ht0 := ht.1
  have hq2 : 2 ≤ q := by omega
  have hq0 := zero_lt_one.trans (q_gt hq2)
  have h1 := sub_pos.mpr (q_gt hq2)
  have hx0 := hx.1
  have hx1 := hx.2
  have hy : t*x ∈ Ico (0:ℝ) 1 := ⟨by positivity,
    (mul_le_of_le_one_right ht0.le hx1).trans_lt ht.2⟩
  have hy' : t*x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hy
  have h (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      A*integrand q (t*x) v < B*integrand q x v := by
    have hv0 := hv.1
    have hv1 := sub_pos.mpr hv.2
    have hz : x*v ∈ Ico (0:ℝ) 1 :=
      ⟨by positivity,(mul_le_of_le_one_left hv0.le hx1).trans_lt hv.2⟩
    have hw : t*x*v ∈ Ico (0:ℝ) 1 :=
      ⟨by positivity,(mul_le_of_le_one_left hv0.le hy.2.le).trans_lt hv.2⟩
    rw [integrand_formula hq2 hy' hv,integrand_formula hq2 hx hv,← mul_div_assoc,
        ← mul_div_assoc,div_lt_div_iff₀ (den_pos hq2 hw) (den_pos hq2 hz)]
    have hh : A * den q (x*v) < B * den q (t*x*v) := by
      rw [mul_assoc t]; exact den_bound hq hc hc' ht _
    linarith only [mul_lt_mul_of_pos_right hh
      (show 0 < ((q:ℝ)-1)*q*(1-v) by positivity)]
  have hi : (∫ v in (0:ℝ)..1, A*integrand q (t*x) v) <
      ∫ v in (0:ℝ)..1, B*integrand q x v := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      ((integrand_cont hq2 hy').const_mul A) ((integrand_cont hq2 hx).const_mul B)
      ?_ ⟨1/2,by norm_num,h _ (by norm_num)⟩
    intro v hv
    rcases hv.2.eq_or_lt with he|he
    · subst v
      have hz : integrand q (t*x) 1 = 0 := by
        have hv : ((q:ℝ)-1)*(t*x) ≠ -1 := by nlinarith [mul_nonneg h1.le hy.1]
        have hw : -(t*x) ≠ -1 := by linarith [hy.2]
        simp [integrand,weight,hv,hw]
      rw [hz,mul_zero]
      have hb : 0 < B := by unfold B; positivity
      obtain ⟨h₂,h₃⟩ := (domain_iff hq2).mp (dom_nonneg hq2 hx)
      exact mul_nonneg hb.le (add_nonneg
        (mul_nonneg (sq_nonneg _) (weight_nonneg _ h₂ _ (by simp)))
        (mul_nonneg h1.le (weight_nonneg _ h₃ _ (by simp))))
    exact (h v ⟨hv.1,he⟩).le
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integrand_eq hq2 hy',integrand_eq hq2 hx,← mul_assoc,← mul_assoc B] at hi
  exact lt_of_mul_lt_mul_right hi hq0.le

theorem positive_edge (hq : 3 ≤ q) (hc : 0 ≤ c) (hc' : c ≤ cSym q)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    R q c t x + c*q*(R q c t x-t^2) < q*t^2/(1-t+q*t) := by
  have hq2 : 2 ≤ q := by omega
  have h1 := sub_pos.mpr (q_gt hq2)
  have hp := sub_pos.mpr ht.2
  have ht0 := ht.1
  have ha : 0 < 1-t+q*t := by positivity
  let k := c*((q:ℝ)-1)/2
  have hk : 0 ≤ k := by unfold k; positivity
  have h := edge_integral hq hc hc' ht hx
  have hh := H_pos hq2 (dom_nonneg hq2 hx)
  have hb : 0 < H q x+k := by positivity
  change t^2*(H q (t*x)+k)/(H q x+k) + c*q*(t^2*(H q (t*x)+k)/(H q x+k)-t^2) < _
  rw [div_sub' hb.ne',← mul_div_assoc,← add_div,div_lt_div_iff₀ hb ha]
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ht0 2),
    mul_nonneg (mul_nonneg (mul_nonneg hk h1.le) hp.le) (sq_nonneg t)]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
