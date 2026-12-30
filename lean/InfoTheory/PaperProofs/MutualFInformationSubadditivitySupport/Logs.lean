import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Character
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def logs (k l x : ℝ) := (k*x-l)*log x

theorem logs_one (k l : ℝ) : logs k l 1 = 0 := by simp [logs]

theorem logs_deriv (k l : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logs k l) (k*log x + k - l*x⁻¹) x := by
  have h := (((hasDerivAt_id' x).const_mul k).sub_const l).mul (Real.hasDerivAt_log hx.ne')
  convert h using 1
  · rfl
  · simp [sub_mul,mul_assoc,mul_inv_cancel₀ hx.ne']
    ring

theorem logs_second (k l : ℝ) : HasDerivAt (deriv (logs k l)) (k+l) 1 := by
  have h : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).inv (by simp)
  have e := (((Real.hasDerivAt_log one_ne_zero).const_mul k).add_const k).fun_sub (h.const_mul l)
  simp only [inv_one,mul_one,mul_neg,sub_neg_eq_add] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with x hx
  exact (logs_deriv k l hx).deriv

set_option maxHeartbeats 700000 in
theorem logs_cost (k l : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cost (logs k l) c a b =
      k * (-(a*b)*(log c+2)+c*(a+b)+(c-1)) + l * (c*log c+(a+b)-c-1) := by
  rw [cost,(logs_deriv k l ha).deriv,(logs_deriv k l hb).deriv,(logs_second k l).deriv]
  unfold logs
  rw [Real.log_div (mul_pos ha hb).ne' hc.ne',Real.log_mul ha.ne' hb.ne']
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``logs, ``logs_one, ``logs_deriv, ``logs_second, ``logs_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
