import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Penalty
import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem exponent_lower (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000) :
    8 + 198/1000 + 2*((87/1000)/q.val - 1) ≤ rate q := by
  unfold rate
  have ht : 0 < 2-q.val := by linarith
  field_simp
  nlinarith only [k,mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 1-q.val by linarith)]

theorem exp_eight : (271828/100000 : ℝ)^8 ≤ exp 8 := by
  have h : (271828/100000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have he := pow_le_pow_left₀ (by norm_num) h 8
  rw [← exp_nat_mul] at he
  norm_num at he ⊢
  exact he

theorem exp_bound (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000) :
    (271828/100000 : ℝ)^8 * (1198/1000) * ((87/1000)/q.val)^2 ≤ exp (rate q) := by
  apply le_trans _ (exp_le_exp.mpr (exponent_lower q h k))
  rw [exp_add,exp_add,show exp (2*((87/1000)/q.val - 1)) = exp ((87/1000)/q.val-1)^2 by rw [two_mul,exp_add,sq]]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul exp_eight (by linarith [add_one_le_exp (198/1000)]) (by norm_num)
      (exp_pos _).le
  apply pow_le_pow_left₀ (by positivity)
  linarith [add_one_le_exp ((87/1000)/q.val-1)]

theorem left_bound (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000) :
    2*exp (-rate q)/q.val^2 < 74/1000 := by
  have he := exp_bound q h k
  rw [div_pow] at he
  rw [exp_neg]
  field_simp at he ⊢
  linarith

open Lean in
run_cmd do
  for n in #[``exponent_lower, ``exp_eight, ``exp_bound, ``left_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
