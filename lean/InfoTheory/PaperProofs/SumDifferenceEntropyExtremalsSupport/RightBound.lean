import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Expand
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem log_lower {x : ℝ} (h : 0 < x) (k : x ≤ 87/1000) :
    2383/1000 ≤ -log x := by
  have he := log_le_sub_one_of_pos (show 0 < (2:ℝ)^3*x by positivity)
  rw [log_mul (by positivity) h.ne', log_pow] at he
  norm_num at he
  linarith only [he,k,log_two_gt_d9]

theorem right_bound (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000) :
    1466/1000 ≤ (F q - q.val^2*log 2)/q.val := by
  apply le_trans _ (F_lower q h (by linarith))
  have a := mul_le_mul_of_nonneg_left (log_lower h k) (by linarith : 0 ≤ 1-2*q.val)
  have b := mul_le_mul_of_nonneg_left log_two_lt_d9.le (by linarith : 0 ≤ 2-q.val)
  linarith only [a,b,k]

theorem K_lower (hc : 1053568631/1000000000 ≤ cmax G) : 5084/100000 ≤ K G := by
  have h : 0 < cmax G := by linarith
  unfold K
  rw [le_sub_comm,div_le_iff₀ h]
  linarith

open Lean in
run_cmd do
  for n in #[``log_lower, ``right_bound, ``K_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
