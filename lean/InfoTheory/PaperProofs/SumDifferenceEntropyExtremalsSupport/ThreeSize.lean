import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ThreeTail
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.MainBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem three_size {q : Weight} (H : Tiny q) :
    q.val/2*ell q ≤ (R₃ q).entropy ∧ (R₃ q).entropy ≤ q.val/2*ell q + q.val ∧
    (R₃ q).entropy ≤ 1 := by
  have h := H.pos
  have hk := H.quarter
  obtain ⟨ha,hb⟩ := small_h (by positivity : 0 < q.val/2) (by linarith)
  rw [log_div h.ne' (by norm_num)] at ha hb
  rw [three_H]
  have he := H.qL
  unfold ell at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,h,hk,he,mul_le_mul_of_nonneg_left hk h.le,
    mul_le_mul_of_nonneg_left (show 0 ≤ log 2 by linarith [log_two_gt_d9]) h.le,
    mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) h.le,sq_nonneg q.val]

theorem three_collision {q : Weight} (H : Tiny q) :
    2*q.val^2*(1-q.val)*log 2 ≤ mainOverlap q (R₃ q) 1 ∧
    mainOverlap q (R₃ q) 1 ≤ 2*q.val^2*log 2 := by
  have hp := H.pos
  have hk := H.quarter
  have ht : 0 < 1-q.val := by linarith
  constructor
  · have h₀ := conv_atom (R₃ q) (R₃ q) 1 1
    rw [three_one] at h₀
    have he : 1-q.val ≤ ((R₃ q).conv (R₃ q)).pmf (1+1) := by apply le_trans _ h₀; linarith only [sq_nonneg q.val]
    rw [mainOverlap, mul_assoc 2 (q.val^2)]
    apply balanced_overlap (by positivity)
    · rw [show (1:ℤ)+1 = 2 by norm_num,three_two]
      exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hu := main_bound q (R := R₃ q) (by norm_num : (1:ℤ) ≠ 0)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [three_one,one_div,log_inv] at hu
  linarith only [hu,mul_nonneg (pow_nonneg hp.le 3) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

open Lean in
run_cmd do
  for n in #[``three_size, ``three_collision] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
