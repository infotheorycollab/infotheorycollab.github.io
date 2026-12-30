import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AverageNorm

/-! On the fixed deletion disk the absolute mask weights consume less than half of the exponential mixed-difference decay. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Mask Stretch Spectral

theorem fixed_moment {z : ℂ} (hz : ‖z‖ ≤ 1/10000) (n : ℕ) :
    (∑ D : Word n, ‖weightC z D‖ * exp (deletions D : ℝ)) ≤ exp ((n:ℝ)/2500) := by
  rw [absolute_moment]
  have hv := norm_sub_le (1:ℂ) z
  rw [norm_one] at hv
  have hh : ‖z‖ * exp 1 + ‖1-z‖ ≤ exp (1/2500) := by
    linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (norm_nonneg z),add_one_le_exp (1/2500)]
  refine (pow_le_pow_left₀ (by positivity) hh n).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  ring

theorem fixed_norm (hn : 1000 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1/10000) :
    rms (averageDiff (n := n) z) ≤ 4*n * exp (-3*(n:ℝ)/5000) := by
  have hp : (1:ℝ) ≤ 2 := by norm_num
  rw [← two_norm,show averageDiff (n := n) z =
    fun x => ∑ D : Word n, weightC z D * scoreDiff x D from
      funext (difference_sum (by omega) z)]
  refine (normP_sum hp univ (fun D x => weightC z D * scoreDiff x D)).trans ?_
  calc
    _ ≤ ∑ D : Word n, 4*n * exp (-(n:ℝ)/1000) *
          (‖weightC z D‖ * exp (deletions D : ℝ)) := by
      apply sum_le_sum
      intro D _
      rw [normP_mul hp,two_norm,mul_left_comm _ ‖weightC z D‖]
      exact mul_le_mul_of_nonneg_left (score_norm hn D) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (fixed_moment hz n) (by positivity)).trans_eq ?_
      rw [mul_assoc,← exp_add,show -(n:ℝ)/1000+n/2500 = -3*n/5000 by ring]

open Lean in
run_cmd do
  for nm in #[``fixed_moment,``fixed_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
