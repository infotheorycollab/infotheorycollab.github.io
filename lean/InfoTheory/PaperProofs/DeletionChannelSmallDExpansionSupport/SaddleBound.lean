import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

import Mathlib.Analysis.SpecialFunctions.Exp

/-! Uniform saddle upper estimate. A fixed fraction of the exponential weight controls the logarithmic tail at every run length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

variable {a x m : ℝ}

theorem first_saddle (ha : 0 < a) (x : ℝ) :
    x * exp (-(a*x)) ≤ exp (-1)/a := by
  rw [le_div_iff₀ ha,mul_comm _ a,← mul_assoc]
  exact mul_exp_neg_le_exp_neg_one _

theorem second_saddle (ha : 0 < a) (hx : 0 ≤ x) :
    x^2 * exp (-(a*x)) ≤ (2*exp (-1)/a)^2 := by
  have hh := first_saddle (half_pos ha) x
  rw [div_div_eq_mul_div] at hh
  rw [mul_comm (exp (-1)) 2] at hh
  have he : ((x * exp (-(a/2*x)))^2) = x^2*exp (-(a*x)) := by
    rw [mul_pow,← exp_nat_mul]
    norm_num
    ring_nf
    simp
  rw [← he]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem log_saddle (ha : 0 < a) (hm : 1 ≤ m) (hx : 0 ≤ x) :
    (m*x)*log (m*x)*exp (-(a*x)) ≤ m*(log m*(exp (-1)/a) + (2*exp (-1)/a)^2) := by
  have hp : 0 < m := by linarith
  have hl := log_nonneg hm
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [mul_zero,zero_mul]
    positivity
  rw [log_mul hp.ne' h.ne']
  have hu : x*log x*exp (-(a*x)) ≤ (2*exp (-1)/a)^2 := by
    refine le_trans ?_ (second_saddle ha hx)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h]) hx
  calc
    _ = m*(log m*(x*exp (-(a*x))) + x*log x*exp (-(a*x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (first_saddle ha x) hl) hu) hp.le

open Lean in
run_cmd do
  for nm in #[``first_saddle,``second_saddle,``log_saddle] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
