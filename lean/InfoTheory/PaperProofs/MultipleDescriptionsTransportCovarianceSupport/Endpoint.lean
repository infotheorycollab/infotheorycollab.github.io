import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Parametric
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveBase
import Mathlib.Analysis.Calculus.LHopital

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric
open Set Filter Topology
open Positive (s q K sq2 rt_low rt_high s_pos q_pos)

lemma endpoint_pos : 0 < endpoint := by unfold endpoint; positivity
lemma endpoint_gt : 1 < endpoint := by unfold endpoint; linarith [rt_low]
lemma endpoint_prod : s*endpoint = 1 := by unfold s endpoint; nlinarith [sq2]
lemma endpoint_sub : endpoint-1 = Real.sqrt 2 := by unfold endpoint; ring
lemma alpha_end : α endpoint = s := by
  have hp := endpoint_pos
  unfold α
  rw [endpoint_sub,sq2,div_eq_iff (by positivity : (2:ℝ)*endpoint ≠ 0)]
  linarith [endpoint_prod]

lemma beta_end : β endpoint = endpoint := by unfold β endpoint; nlinarith [sq2]

lemma denom_end : 2 + 1 / α endpoint + 1 / β endpoint = 2 * endpoint := by
  have ha : 1 / s = endpoint := by
    rw [div_eq_iff s_pos.ne']; linarith [endpoint_prod]
  have hb : 1 / endpoint = s := (div_eq_iff endpoint_pos.ne').mpr endpoint_prod.symm
  rw [alpha_end,beta_end,ha,hb]
  unfold endpoint s
  ring

lemma D_end : D endpoint = threshold := by
  have hp := endpoint_pos
  unfold D
  rw [denom_end, div_eq_iff (by positivity)]
  change 1 = s/2 * (2*endpoint)
  linarith [endpoint_prod]

lemma slope_end : slope endpoint = 0 := by
  simp [slope,endpoint_sub,sq2]

lemma alpha_deriv : HasDerivAt α s endpoint := by
  have hp := endpoint_pos
  have h := (((hasDerivAt_id' endpoint).sub_const 1).pow 2).div
    ((hasDerivAt_id' endpoint).const_mul 2) (by dsimp; positivity)
  convert h using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  rw [endpoint_sub, sq2]
  field_simp
  have hse : s*endpoint^2 = endpoint := by
    rw [sq, ← mul_assoc, endpoint_prod, one_mul]
  have hprod := endpoint_prod
  unfold s at hprod
  linarith [hse, hprod]

lemma beta_deriv : HasDerivAt β endpoint endpoint := by
  convert ((((hasDerivAt_id' endpoint).pow 2).sub_const 1).div_const 2) using 1 <;> try rfl
  norm_num
  <;> ring

lemma D_deriv : HasDerivAt D (Real.sqrt 2 * q^2) endpoint := by
  have ha := alpha_deriv.inv (by rw [alpha_end]; exact s_pos.ne')
  have hb := beta_deriv.inv (by rw [beta_end]; exact endpoint_pos.ne')
  rw [alpha_end, show -s/s^2 = -endpoint by
    rw [div_eq_iff (pow_ne_zero 2 s_pos.ne')]
    nlinarith [congrArg (fun x => x*s) endpoint_prod]] at ha
  rw [beta_end, show -endpoint/endpoint^2 = -s by
    rw [div_eq_iff (pow_ne_zero 2 endpoint_pos.ne')]
    nlinarith [congrArg (fun x => x*endpoint) endpoint_prod]] at hb
  have he : 2 + (α endpoint)⁻¹ + (β endpoint)⁻¹ = 2 * endpoint := by
    simpa only [one_div] using denom_end
  have h := ((ha.const_add 2).add hb).inv (by
    change 2 + (α endpoint)⁻¹ + (β endpoint)⁻¹ ≠ 0
    rw [he]; exact mul_ne_zero two_ne_zero endpoint_pos.ne')
  simp only [Pi.inv_apply,Pi.add_apply,he] at h
  have ht : -(-endpoint + -s) / (2*endpoint)^2 = Real.sqrt 2*q^2 := by
    have hq : q*endpoint = Real.sqrt 2/2 := by unfold q endpoint; nlinarith [sq2]
    rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero endpoint_pos.ne'))]
    have hq' : q^2*endpoint^2 = 1/2 := by rw [← mul_pow,hq]; nlinarith [sq2]
    have hs : endpoint+s = 2*Real.sqrt 2 := by unfold endpoint s; ring
    linarith [congrArg (fun x => Real.sqrt 2*x) hq']
  rw [ht] at h
  unfold D
  simpa only [one_div,Pi.inv_def,Pi.add_def] using h

lemma slope_deriv : HasDerivAt slope (2*Real.sqrt 2 / Real.log 2) endpoint := by
  have h := ((((hasDerivAt_id' endpoint).sub_const 1).pow 2).div_const 2).log
    (by dsimp; rw [endpoint_sub,sq2]; norm_num)
  convert h.const_mul (2/Real.log 2) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  rw [endpoint_sub,sq2]
  ring

run_cmd do
  for result in [``endpoint_pos,``endpoint_gt,``endpoint_prod,``endpoint_sub,``alpha_end,
      ``beta_end,``denom_end,``D_end,``slope_end,``alpha_deriv,``beta_deriv,``D_deriv,
      ``slope_deriv] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric
