import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Power
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Bound

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {a : ℝ}

theorem power_zero_limit (ha : 0 < a) :
    Tendsto (rawPower a) (𝓝[>] 0) (𝓝 ((-1)/(a*(a-1)))) := by
  have hc := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  unfold rawPower
  simpa [Real.zero_rpow ha.ne'] using
    (((hc.continuousWithinAt (s := Ioi 0)).tendsto.sub_const 1).div_const (a*(a-1)))

theorem power_end_limits (ha : 0 < a) (hb : a < 1) :
    Tendsto (Duo.ratioF (rawPower a)) atTop (𝓝 0) ∧
      Tendsto (deriv (rawPower a)) atTop (𝓝 0) := by
  have hm : Tendsto (fun x : ℝ => x^(a-1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (sub_pos.mpr hb)
  constructor
  · have h := (hm.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))).div_const (a*(a-1))
    rw [sub_zero,zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Duo.ratioF,rawPower,Real.rpow_sub_one hx.ne']
    ring
  · have h := hm.div_const (a-1)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (rawPower_deriv ha.ne' hx).deriv.symm

def golden : ℝ := (Real.sqrt 5-1)/2

theorem below_golden (ha : 0 < a) (hb : a < golden) : a < 1 ∧ 0 < 1-a-a^2 := by
  have hr : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  unfold golden at hb
  constructor
  · nlinarith
  · nlinarith [mul_pos (show 0 < Real.sqrt 5-(2*a+1) by linarith)
      (show 0 < Real.sqrt 5+(2*a+1) by linarith)]

theorem fraction_failure (ha : 0 < a) (hb : a < golden) : ¬Subadd (rawPower a) := by
  intro h
  obtain ⟨hu,hp⟩ := below_golden ha hb
  obtain ⟨hm,hd⟩ := power_end_limits ha hu
  have hf := rawPower_deriv ha.ne' (show (0:ℝ)<1 from one_pos)
  have hk := rawPower_second ha.ne' hu.ne
  have he := Duo.bounded (rawPower_four ha.ne' hu.ne h) hf.continuousAt (rawPower_one a)
    hk.continuousAt (power_zero_limit ha) hm hd
  rw [hf.deriv,hk.deriv,Real.one_rpow] at he
  have hb' : a-1 < 0 := sub_neg.mpr hu
  have e := mul_nonneg_of_nonpos_of_nonpos he (mul_neg_of_pos_of_neg ha hb').le
  have heq : ((-1)/(a*(a-1))+2*(1/(a-1))+1)*(a*(a-1)) = -(1-a-a^2) := by
    field_simp [hb'.ne]
    ring
  linarith

open Lean in
run_cmd do
  for n in #[``power_zero_limit, ``power_end_limits, ``golden, ``below_golden, ``fraction_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
