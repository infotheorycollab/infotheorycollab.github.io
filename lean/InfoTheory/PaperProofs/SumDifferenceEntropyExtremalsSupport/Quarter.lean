import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.RightBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem quarter_log {x : ℝ} (h : 0 < x) (k : x ≤ 1/4) :
    2*log 2 ≤ -log x := by
  have ht := log_nonpos (by positivity : 0 ≤ (2:ℝ)^2*x) (by linarith)
  rw [log_mul (by positivity) h.ne',log_pow] at ht
  norm_num at ht
  linarith

theorem quarter_F (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) :
    q.val*(-log q.val)/10 ≤ F q := by
  have hl := quarter_log h k
  have hm := (le_div_iff₀ h).mp (F_lower q h (by linarith))
  have hb : (-log q.val)/10 ≤
      (1-2*q.val)*(-log q.val) - (2-q.val)*log 2 + (1-2*q.val) + q.val*log 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 9/10-2*q.val)
    have h₂ := mul_le_mul_of_nonneg_right k (by linarith [log_two_gt_d9] : 0 ≤ log 2)
    linarith only [h₁,h₂,k,log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hb h.le,hm]

theorem F_range (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) :
    q.val*(-log q.val+1-2*log 2) - 4*q.val^2*(-log q.val) ≤ F q ∧
    F q ≤ q.val*(-log q.val+1-2*log 2) := by
  have hl := quarter_log h k
  have h₁ := (le_div_iff₀ h).mp (F_lower q h (by linarith))
  constructor
  · have h₂ : 1 ≤ -log q.val + log 2 := by linarith [log_two_gt_d9]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg q.val)]
  rw [F_identity q h (by linarith)]
  have h₂ := log_le_sub_one_of_pos (show 0 < 1+q.val by positivity)
  have h₃ := log_nonpos (show 0 ≤ 1-q.val by linarith) (by linarith)
  have h₄ : log 2 ≤ -log q.val := by linarith [log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-q.val^2 by nlinarith),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q.val*(1-q.val) by nlinarith) h₃,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg q.val),pow_nonneg h.le 3]

theorem bin_square {x : ℝ} (h : 0 < x) (k : x ≤ 1/4) :
    binEnt (x^2) ≤ 3*x^2*(-log x) := by
  have hl := quarter_log h k
  have ht := tangent (show 0 ≤ 1-x^2 by nlinarith) zero_lt_one
  rw [log_one] at ht
  unfold binEnt
  rw [entTerm,ite_eq_right (by positivity : 0 < x^2).not_ge,log_pow]
  norm_num
  linarith only [ht,mul_le_mul_of_nonneg_left
    (show 1 ≤ -log x by linarith [log_two_gt_d9]) (sq_nonneg x)]

open Lean in
run_cmd do
  for n in #[``quarter_log, ``quarter_F, ``F_range, ``bin_square] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
