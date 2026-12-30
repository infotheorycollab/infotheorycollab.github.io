import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FairLaw

/-! Normalize the affine renewal family. Its score has zero mean under the fair geometric law and a uniform lower bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def lengthLog (k : ℕ) := fairRun.mass k * ((k+1:ℝ)*log (k+1:ℝ))

def center := (∑' k, lengthLog k) / 2

theorem length_sum : HasSum lengthLog (2*center) := by
  rw [show 2*center = ∑' k, lengthLog k by unfold center; ring]
  have hg := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff 1).mpr hg)
  · intro k
    unfold lengthLog
    exact mul_nonneg (fairRun.nonneg k) (mul_nonneg (by positivity) (log_nonneg (by simp)))
  · intro k
    have hh := log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+1)
    unfold lengthLog
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith : (k+1:ℝ)*log (k+1:ℝ) ≤ (k+1:ℝ)^2)
      (fairRun.nonneg k)

theorem centered_total :
    HasSum (fun k => fairRun.mass k * centered center k) 0 := by
  have hh := length_sum.sub (fair_residual.mean.mul_right center)
  rw [sub_self] at hh
  convert hh using 1
  funext k
  unfold lengthLog centered
  ring

theorem perturb_total (t : ℝ) :
    HasSum (fun k => fairRun.mass k * (1+t*centered center k)) 1 := by
  have hh := fairRun.total.add (centered_total.mul_left t)
  rw [mul_zero,add_zero] at hh
  convert hh using 1
  funext k
  ring

theorem score_below (k : ℕ) : -exp (center-1) ≤ centered center k := by
  have hp : 0 < (k+1:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (div_pos (exp_pos (center-1)) hp)
  rw [log_div (exp_pos _).ne' hp.ne',log_exp] at hh
  have ht := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul (_ / _) 1,div_mul_cancel₀ _ hp.ne'] at ht
  unfold centered
  linarith

open Lean in
run_cmd do
  for nm in #[``length_sum,``centered_total,``perturb_total,``score_below] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
