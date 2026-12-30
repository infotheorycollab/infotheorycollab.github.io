import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevLine

/-! Scalar estimate from §1 of "When the pair bound gives the decoding exponent",
https://itsdavis.com/solved-conjectures/results/bsc-reliability/proof/,
with logarithms in nats. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real
variable {p t r : ℝ}

def slope (t : ℝ) := (1-2*t)*gvSlope t/(2*t*(1-t))

def correction (r v : ℝ) := v^2/(4*r*(1-r))-v/2

theorem ratio_lower (ht : 0 < t ∧ t < 1/2) : 2*(1-2*t) ≤ gvSlope t := by
  have h : 0 < 1-t := by linarith [ht.2]
  have hb := bern_pinsker (u:=t) (v:=1-t) ⟨ht.1.le,by linarith [ht.2]⟩ ⟨h,by linarith [ht.1]⟩
  unfold bernCost at hb
  rw [show 1-(1-t) = t by ring] at hb
  rw [gvSlope,log_div h.ne' ht.1.ne']
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*t by linarith [ht.2])
  linarith only [hb]

theorem cost_upper (ht : 0 < t ∧ t < 1) (hr : 0 < r ∧ r < 1) :
    bernCost r t ≤ (r-t)^2/(t*(1-t)) := by
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have hr' : 0 < 1-r := sub_pos.mpr hr.2
  have ha := log_le_sub_one_of_pos (div_pos hr.1 ht.1)
  have hb := log_le_sub_one_of_pos (div_pos hr' ht')
  rw [log_div hr.1.ne' ht.1.ne'] at ha
  rw [log_div hr'.ne' ht'.ne'] at hb
  calc
    _ ≤ r*(r/t-1)+(1-r)*((1-r)/(1-t)-1) := by
      unfold bernCost
      linarith only [mul_le_mul_of_nonneg_left ha hr.1.le,mul_le_mul_of_nonneg_left hb hr'.le]
    _ = _ := by have := ht.1; field_simp; ring

theorem correction_eq (ht : 0 < t ∧ t < 1/2) (hr : 0 < r ∧ r < 1)
    {v : ℝ} (hv : v = 2*(r*(1-2*t*(1-t))-t^2)/(1-2*t)) :
    correction r v = 2*t*(1-t)*(r-t)/(1-2*t) +
      (r-t)^2/(1-2*t)^2*(1+(r-t)^2/(r*(1-r))) := by
  have ha : 0 < 1-2*t := by linarith [ht.2]
  have hb : 0 < 1-r := sub_pos.mpr hr.2
  have hc := hr.1
  rw [correction,hv]
  field_simp
  ring

theorem scalar_bound (hp : 0 < p ∧ p < 1/2) (hr : 0 < r ∧ r < 1)
    {v : ℝ} (hv : r = p+(1/2-p)*v) :
    bernCost r p ≤ bernCost (criticalBias p) p + slope (criticalBias p)*correction r v := by
  let t := criticalBias p
  obtain ⟨ht,hs⟩ := critical_bias_slope hp
  change 0 < t ∧ t < 1/2 at ht
  have ht₀ := ht.1
  have ha : 0 < 1-2*t := by linarith [ht.2]
  have hb : 0 < 1-t := by linarith [ht.2]
  have hc : 0 < 1-p := by linarith [hp.2]
  have hd : 0 < 1-r := sub_pos.mpr hr.2
  have he : p*(1-2*t*(1-t)) = t^2 := by
    rw [← show shellDistance p = 2*t*(1-t) from (critical_parameters hp).2.2.1]
    exact (critical_parameters hp).2.2.2
  have hv' : v = 2*(r*(1-2*t*(1-t))-t^2)/(1-2*t) := by
    rw [eq_div_iff ha.ne',hv]
    linear_combination 2*(v-1)*he
  have hf : bernCost r p = bernCost t p + gvSlope t*(r-t)+bernCost r t := by
    change gvSlope p = 2*gvSlope t at hs
    rw [gvSlope,gvSlope,log_div hc.ne' hp.1.ne',log_div hb.ne' ht₀.ne'] at hs
    rw [gvSlope,log_div hb.ne' ht₀.ne']
    unfold bernCost
    linear_combination (r-t)*hs
  have hg := ratio_lower ht
  have hi : 0 < gvSlope t := by linarith
  have hj : 0 ≤ slope t := by unfold slope; positivity
  have hk : 1/(t*(1-t)) ≤ slope t/(1-2*t)^2 := by
    unfold slope
    field_simp
    rw [le_div_iff₀ (by linarith : 0 < 1-t*2)]
    linarith only [hg]
  have hl : 0 ≤ (r-t)^2/(r*(1-r)) := by have := hr.1; positivity
  have hm : bernCost r t ≤ slope t*((r-t)^2/(1-2*t)^2*(1+(r-t)^2/(r*(1-r)))) := by
    refine (cost_upper ⟨ht₀,by linarith [ht.2]⟩ hr).trans ?_
    calc
      _ = 1/(t*(1-t))*(r-t)^2 := by ring
      _ ≤ slope t/(1-2*t)^2*(r-t)^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = slope t*((r-t)^2/(1-2*t)^2*1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)) hj
  have hn : slope t*(2*t*(1-t)*(r-t)/(1-2*t)) = gvSlope t*(r-t) := by
    unfold slope
    field_simp
  rw [hf,correction_eq ht hr hv',mul_add]
  change _ ≤ bernCost t p + (slope t*_ + slope t*_)
  linarith only [hm,hn]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``ratio_lower,``cost_upper,``correction_eq,``scalar_bound] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
