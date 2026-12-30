import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Quadratic

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

variable {q : ℕ} {x t v c : ℝ}

def den (q : ℕ) (s : ℝ) := (1 + ((q:ℝ)-1)*s)*(1-s)

lemma den_pos (hq : 2 ≤ q) (hx : x ∈ Ico (0:ℝ) 1) : 0 < den q x := by
  have := sub_pos.mpr (q_gt hq)
  have := hx.1
  exact mul_pos (by positivity) (sub_pos.mpr hx.2)

lemma den_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hc' : c ≤ cSym q)
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    (1+c*q)*(1-t+q*t)*den q x < (q+c*q*(1-t+q*t))*den q (t*x) := by
  obtain ⟨h,h'⟩ := delta_bounds hq hc hc'
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp := quadratic_pos hq' (show 0 ≤ c*q by positivity) h h' (Ioo_subset_Icc_self ht) x
  unfold den
  linarith only [mul_pos (sub_pos.mpr ht.2) hp]

def integrand (q : ℕ) (x v : ℝ) :=
  ((q:ℝ)-1)^2 * weight (((q:ℝ)-1)*x) v + ((q:ℝ)-1)*weight (-x) v

lemma dom_nonneg (hq : 2 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) : x ∈ domain q :=
  ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) (sub_pos.mpr (q_gt hq)).le).trans hx.1,hx.2⟩

lemma integrand_cont (hq : 2 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) :
    ContinuousOn (integrand q x) (Icc 0 1) := by
  obtain ⟨h,h'⟩ := (domain_iff hq).mp (dom_nonneg hq hx)
  exact ((weight_cont h).const_mul _).add ((weight_cont h').const_mul _)

lemma integrand_eq (hq : 2 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ v in (0:ℝ)..1, integrand q x v) = H q x * q := by
  have hx' := dom_nonneg hq hx
  obtain ⟨h,h'⟩ := (domain_iff hq).mp hx'
  unfold integrand
  rw [intervalIntegral.integral_add ((weight_int h).const_mul _) ((weight_int h').const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      H_split hq hx',div_mul_cancel₀ _ (zero_lt_one.trans (q_gt hq)).ne']
  rfl

lemma integrand_formula (hq : 2 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    integrand q x v = ((q:ℝ)-1)*q*(1-v)/den q (x*v) := by
  have ha := sub_pos.mpr (q_gt hq)
  have hx0 := hx.1
  have hv0 := hv.1
  have h1 : 0 < 1+((q:ℝ)-1)*x*v := by positivity
  have hv' : x*v < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hv.1.le hx.2) hv.2
  have h2 := sub_pos.mpr hv'
  have hm : weight (-x) v = (1-v)/(1-x*v) := by
    unfold weight
    split
    · next h => rw [show x = 1 by linarith,one_mul,div_self (sub_pos.mpr hv.2).ne']
    · rw [neg_mul,sub_eq_add_neg (1:ℝ) (x*v)]
  rw [integrand,hm,weight,if_neg (by nlinarith : ((q:ℝ)-1)*x ≠ -1),den,← mul_assoc ((q:ℝ)-1) x v]
  rw [← mul_div_assoc,← mul_div_assoc,div_add_div _ _ h1.ne' h2.ne',div_left_inj' (mul_pos h1 h2).ne']
  <;> ring

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
