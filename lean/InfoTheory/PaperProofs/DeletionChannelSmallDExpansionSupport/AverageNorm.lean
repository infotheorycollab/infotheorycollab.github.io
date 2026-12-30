import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScoreNorm

/-! The Bernoulli polynomial mixed difference is exponentially small in the uniform quadratic norm. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

open Stretch Spectral

def averageDiff (z : ℂ) (x : Word n) :=
  average z x + average z (slice (padded x) 1 (n-2)) -
    average z (slice (padded x) 0 (n-1)) - average z (slice (padded x) 1 (n-1))

theorem difference_sum (hn : 2 ≤ n) (z : ℂ) (x : Word n) :
    averageDiff z x = ∑ D : Word n, weightC z D * scoreDiff x D := by
  rw [averageDiff,mean_score z x 1 (n-2) (by omega),mean_score z x 0 (n-1) (by omega),
      mean_score z x 1 (n-1) (by omega)]
  simp only [average,scoreDiff,restricted,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

theorem absolute_moment (n : ℕ) (z : ℂ) :
    (∑ D : Word n, ‖weightC z D‖ * exp (deletions D : ℝ)) =
      (‖z‖ * exp 1 + ‖1-z‖)^n := by
  induction n with
  | zero => simp [Word,deletions,weightC]
  | succ n ih =>
    let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ',← ih,
      add_mul,mul_sum,mul_sum]
    simp [e,weightC,Fin.prod_univ_succ,deletions,Fin.sum_univ_succ,exp_add,
      mul_assoc,mul_left_comm,mul_comm]

theorem moment_bound {z : ℂ} (hz : ‖z‖ * n ≤ 1/4) :
    (∑ D : Word n, ‖weightC z D‖ * exp (deletions D : ℝ)) ≤ 3 := by
  rw [absolute_moment]
  have hv := norm_sub_le (1:ℂ) z
  rw [norm_one] at hv
  have hh : ‖z‖ * exp 1 + ‖1-z‖ ≤ exp (4*‖z‖) := by
    linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (norm_nonneg z),add_one_le_exp (4*‖z‖)]
  refine (pow_le_pow_left₀ (by positivity) hh n).trans ?_
  rw [← exp_nat_mul]
  exact (exp_le_exp.mpr (show n * (4*‖z‖) ≤ 1 by linarith)).trans exp_one_lt_three.le

theorem average_norm (hn : 1000 ≤ n) {z : ℂ} (hz : ‖z‖ * n ≤ 1/4) :
    rms (averageDiff (n := n) z) ≤ 12*n * exp (-(n:ℝ)/1000) := by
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
      refine (mul_le_mul_of_nonneg_left (moment_bound hz) (by positivity)).trans ?_
      exact le_of_eq (by ring)

open Lean in
run_cmd do
  for nm in #[``difference_sum,``absolute_moment,``moment_bound,``average_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
