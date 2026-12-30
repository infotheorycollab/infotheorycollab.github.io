import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ExpBarrier

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {d τ t : ℝ}

def unsaturated (q : ℕ) (d t : ℝ) :=
  1 - log 2 / log q * exp (-(d*(1+((q:ℝ)-1)*t)/q)) *
    (1 - (1-exp (-(d*(1-t)/q)))^(q-1))

lemma unsaturated_branch (hq : 3 ≤ q) (hu : q ≤ 10) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : 1 < d) (hd' : d ≤ (t^2)⁻¹) :
    d*F q t ≤ 2*log q * unsaturated q d t := by
  have hq2 : 2 ≤ q := by omega
  have hp := q_gt hq2
  have hq0 := zero_lt_one.trans hp
  have h1 := sub_pos.mpr hp
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hd0 : 0 < d := by linarith
  have hl := log_pos hp
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let L := (1+((q:ℝ)-1)*t)/q
  have hL : 1/(q:ℝ) ≤ L := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hq0.le
  have hL' : 1/t ≤ L*(t^2)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ ht0 (by positivity)]
    have hh : t ≤ L := by unfold L; rw [le_div_iff₀ hq0]; linarith
    nlinarith
  have he : d*F q t + 2*log 2*exp (-(L*d)) ≤ 2*log q := by
    apply exp_chord (by positivity) hd hd'
    · have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hL))
        (show 0 ≤ 2*log 2 by positivity)
      have hf := (F_strict hq2).monotoneOn (Ioo_subset_Icc_self ht)
        (right_mem_Icc.mpr zero_le_one) ht.2.le
      rw [F_eq q 1,H_one hq2,one_pow,mul_one] at hf
      linarith [exp_start hq]
    · have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hL'))
        (show 0 ≤ 2*log 2 by positivity)
      rw [F_eq q t,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 2 ht0.ne'),mul_one]
      linarith [short_chord hq hu (Ioo_subset_Icc_self ht),exp_end hq ht0]
  have hb : exp (-(d*(1-t)/q)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hm := mul_nonneg (show 0 ≤ 2*log 2*exp (-(L*d)) by positivity)
    (pow_nonneg (sub_nonneg.mpr hb) (q-1))
  rw [unsaturated,show d*(1+((q:ℝ)-1)*t)/q = L*d by unfold L;ring]
  have he' := div_mul_cancel₀ (log 2) hl.ne'
  linear_combination he + hm +
    2 * exp (-(L*d)) * (1 - (1-exp (-(d*(1-t)/q)))^(q-1)) * he'

theorem refined_noncrossing (hq : 3 ≤ q) (hu : q ≤ 10) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : 1 < d) (hd' : d ≤ (t^2)⁻¹) (hp : τ ∈ Ioo (0:ℝ) 1)
    (he : τ * exp (-τ) = d * exp (-d)) :
    d*F q t ≤ 2*log q * min ((1-τ)/(1-τ/d)) (unsaturated q d t) := by
  have hl := log_pos (q_gt (show 2 ≤ q by omega))
  rcases le_total ((1-τ)/(1-τ/d)) (unsaturated q d t) with h|h
  · rw [min_eq_left h]; exact giant_branch hq hu ht hd hd' hp he
  · rw [min_eq_right h]; exact unsaturated_branch hq hu ht hd hd'

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
