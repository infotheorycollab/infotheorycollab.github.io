import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Balance
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def bbSuccess (x : ℝ) := x^2+2/3*x*(1-x)+5/9*(1-x)^2
def bbStep (x : ℝ) := (x^2+((1-x)/3)^2)/bbSuccess x
def bbExponent := log (2/bbSuccess (1/2))/log (6/5)

theorem bb_fixed : bbStep (1/2) = 1/2 ∧ bbSuccess (1/2) = 5/9 := by
  norm_num [bbStep,bbSuccess]

theorem bb_derivative : HasDerivAt bbStep (6/5) (1/2) := by
  have h := hasDerivAt_id' (1/2 : ℝ)
  have g := h.const_sub 1
  have ht := (h.pow 2).add ((g.div_const 3).pow 2)
  have hs : HasDerivAt bbSuccess (4/9) (1/2) := by
    refine (((h.pow 2).add ((h.const_mul (2/3)).mul g)).add
      ((g.pow 2).const_mul (5/9))).congr_deriv ?_
    norm_num
  refine (ht.fun_div hs (by rw [bb_fixed.2]; norm_num)).congr_deriv ?_
  norm_num [bbSuccess]

theorem exponent_comparison :
    bbExponent = log (18/5)/log (6/5) ∧ α < bbExponent := by
  unfold bbExponent
  rw [bb_fixed.2,show (2:ℝ)/(5/9) = 18/5 by norm_num]
  refine ⟨rfl,alpha_bounds.2.trans_lt ?_⟩
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < (6/5)^4) (by norm_num : (6/5:ℝ)^4 < 18/5)
  rw [Real.log_pow] at h
  exact_mod_cast h

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.bb_fixed, ``Bell.bb_derivative, ``Bell.exponent_comparison] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
