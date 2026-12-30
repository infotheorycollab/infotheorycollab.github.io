import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgCurve
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Endpoint

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
open Set Filter Topology Parametric
open InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive (q q_pos K)

lemma odds_deriv : HasDerivAt odds (2/q^2) threshold := by
  have hp : 0 < 1/2+threshold := by linarith [threshold_pos]
  have he : 1/2-2*threshold = q^2 := by
    unfold q threshold
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hv : 0 < 1/2-2*threshold := by linarith [threshold_lt]
  have h := hasDerivAt_id' threshold
  have hu := h.mul (h.const_sub (1/2))
  have hw := (h.const_add (1/2)).mul ((h.const_mul 2).const_sub (1/2))
  have hd := hu.div hw (show (1/2+threshold)*(1/2-2*threshold) ≠ 0 from (mul_pos hp hv).ne')
  convert hd using 1
  · funext x
    simp [odds,div_mul_div_comm]
  · simp only [Pi.mul_apply]
    have h₁ : threshold * (1/2-threshold) = (1/2+threshold)*(1/2-2*threshold) := by
      linarith [threshold_sq]
    rw [h₁,← he]
    rw [div_eq_div_iff hv.ne' (pow_ne_zero 2 (mul_pos hp hv).ne')]
    <;> ring

/-- The EGC endpoint coefficient quoted before the positive-distortion theorem. -/
theorem psi_coefficient :
    Tendsto (fun x => psi x/(x-threshold)^2) (𝓝[<] threshold) (𝓝 (2*K)) := by
  let f := fun x : ℝ => 2 / Real.log 2 * Real.log (odds x)
  have hf : HasDerivAt f (4*K) threshold := by
    have h := (odds_deriv.log (by rw [odds_end]; norm_num)).const_mul (2 / Real.log 2)
    rw [odds_end] at h
    convert h using 1 <;> try rfl
    unfold K
    ring
  have hf₀ : f threshold = 0 := by simp [f,odds_end]
  have hlim : Tendsto (fun x => f x/(2*(x-threshold))) (𝓝[<] threshold) (𝓝 (2*K)) := by
    have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1.div_const 2
    rw [show 4*K/2=2*K by ring] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    rw [slope_def_field,hf₀,sub_zero]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  apply HasDerivAt.lhopital_zero_left_on_Ioc (f' := f) (g' := fun x => 2*(x-threshold))
    threshold_pos _ _ _ _ _ psi_end _ hlim
  · intro x hx
    exact psi_deriv ⟨hx.1,hx.2.le⟩
  · intro x _
    convert (((hasDerivAt_id' x).sub_const threshold).pow 2) using 1 <;> try rfl
    norm_num
  · exact psi_cont.mono Ioc_subset_Icc_self
  · fun_prop
  · intro x hx
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.2.ne)
  · simp

run_cmd do
  for result in [``odds_deriv,``psi_coefficient] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
