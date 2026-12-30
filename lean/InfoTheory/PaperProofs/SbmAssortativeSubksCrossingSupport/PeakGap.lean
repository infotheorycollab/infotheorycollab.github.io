import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PeakOrder
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitGap

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

theorem peak_gap (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) :
    meanR q c k 0 < peakR q c k := by
  obtain ⟨x,hx,hm⟩ := strict_witness hq
  have hs (v : ℝ) (hv : 0 < v) : expPay q c k 0 v < expPay q c k x v := by
    let t := exp (-(v/k))
    have ht : 0 < t := exp_pos _
    have ht1 : t < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hv hk))
    have hd := hm t (unit_domain hq ⟨ht.le,ht1.le⟩) ht1
    unfold expPay
    apply mul_lt_mul_of_pos_left _ (exp_pos _)
    rw [R_zero (by omega) hc,R,lt_div_iff₀ (H_offset_pos hq hc (unit_domain hq hx))]
    exact mul_lt_mul_of_pos_left (add_lt_add_left hd _) (pow_pos ht 2)
  exact lt_of_lt_of_le (tail_strict (expPay_int hq hc hk (left_mem_Icc.mpr zero_le_one))
    (expPay_int hq hc hk hx) (fun v hv => (hs v hv).le) ((eventually_gt_atTop 0).mono hs))
    (mean_le_peak hq hc hk hx)

theorem peak_two (hq : 3 ≤ q) (hc : 0 ≤ c) : 1/2 < peakR q c 2 := by
  have h := peak_gap hq hc (by norm_num : (0:ℝ)<2)
  have he : expPay q c 2 0 = fun v => exp (-2*v) := by
    funext v
    rw [expPay,R_zero (by omega) hc,sq,← exp_add,← exp_add]
    congr 1
    ring
  rw [meanR,he,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)] at h
  norm_num at h
  exact h

theorem peak_hybrid_lt (hq : 3 ≤ q) (hc : 0 < c) (hk : 0 < k) : peakR q c k < peakR q 0 k := by
  obtain ⟨x,hx,he⟩ := peak_attained hq hc.le hk
  have h₂ : 2 ≤ q := by omega
  let A := H q x
  let B := c*((q:ℝ)-1)/2
  have ha : 0 < A := H_pos h₂ (unit_domain hq hx)
  have hb : 0 < B := half_pos (mul_pos hc (sub_pos.mpr (q_gt h₂)))
  have hid : (A+B)*meanR q c k x =
      A*meanR q 0 k x + B*meanR q c k 0 := by
    unfold meanR
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((expPay_int hq le_rfl hk hx).const_mul A)
        ((expPay_int hq hc.le hk (left_mem_Icc.mpr zero_le_one)).const_mul B)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [expPay,R_zero h₂ hc.le]
    simp only [R,zero_mul,zero_div,add_zero]
    let t := exp (-(v/k))
    change (A+B)*(exp (-v)*(t^2*(H q (t*x)+B)/(A+B))) =
      A*(exp (-v)*(t^2*H q (t*x)/A)) + B*(exp (-v)*t^2)
    field_simp
    <;> ring
  rw [he] at hid
  apply lt_of_lt_of_le _ (mean_le_peak hq le_rfl hk hx)
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hid,mul_lt_mul_of_pos_left (peak_gap hq hc.le hk) hb]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
