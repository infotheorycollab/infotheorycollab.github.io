import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Named

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def js (x : ℝ) := (x*log x - (1+x)*log ((1+x)/2))/2

theorem js_dual {x : ℝ} (hx : 0 < x) : js x = x*js x⁻¹ := by
  have he : (1+x⁻¹)/2 = ((1+x)/2)/x := by field_simp;ring
  unfold js
  rw [he,Real.log_div (by positivity) hx.ne',Real.log_inv]
  field_simp <;> ring

theorem js_zero : Tendsto js (𝓝[>] 0) (𝓝 (log 2 / 2)) := by
  have h : Tendsto (fun x : ℝ => x*log x) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have g : ContinuousAt (fun x : ℝ => (1+x)*log ((1+x)/2)) 0 := by
    fun_prop (disch := norm_num)
  unfold js
  simpa [one_div,Real.log_inv] using (h.sub (g.continuousWithinAt
    (s := Ioi 0)).tendsto).div_const 2

theorem js_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt js ((log x - log ((1+x)/2))/2) x := by
  have ha := (hasDerivAt_id' x).const_add 1
  have hb := (ha.div_const 2).log (by positivity)
  have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).fun_sub
    (ha.mul hb)).div_const 2
  convert h using 1
  · rfl
  · simp only [one_mul,mul_inv_cancel₀ hx.ne']
    field_simp <;> ring

theorem js_profile : Profile js (log 2 / 2) (1/4) := by
  apply profile_of_deriv (g := fun x => (log x - log ((1+x)/2))/2) (by norm_num)
    (by norm_num [js]) (fun _ => js_dual) js_zero (fun _ => js_deriv)
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Real.log_div hx'.ne' (by positivity),← Real.log_div hy'.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · norm_num
  · have h := (((hasDerivAt_id' (1:ℝ)).const_add 1).div_const 2).log (by norm_num)
    have e := ((Real.hasDerivAt_log (x := 1) one_ne_zero).fun_sub h).div_const 2
    convert e using 1
    norm_num

open Lean in
run_cmd do
  for n in #[``js, ``js_dual, ``js_zero, ``js_deriv, ``js_profile] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
