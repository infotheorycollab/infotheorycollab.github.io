import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Fixed

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

variable {n : ℕ} {s d t : ℝ}

theorem F_strict (hd : 1/2 ≤ d) (ht : 0 ≤ t) (hs : t < s) : F d t < F d s := by
  have hc : 0 ≤ cutoff d := sqrt_nonneg _
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < d)
  apply sqrt_lt_sqrt (by positivity)
  nlinarith

theorem F_enlarge (hd : 1/2 ≤ d) (hs : 0 < s) (ht : 1 ≤ t) :
    t * F d s ≤ F (t*d) s := by
  have hp : 0 < d := by linarith
  have htd : d ≤ t*d := by nlinarith
  have hu : cutoff d ≤ cutoff (t*d) :=
    sqrt_le_sqrt (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : 2*d ≤ 2*(t*d)) 2)) _)
  rw [F,F, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ t*d)
  apply sqrt_le_sqrt
  nlinarith

theorem basic_penalty (hn : 2 ≤ n) (s : ℝ) :
    penalty n s ≤ (4*(1+4*n))^((n:ℝ)⁻¹) := by
  have hh : 1 ≤ √(2*π) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  apply (penalty_bound hn s).trans
  exact rpow_le_rpow (by positivity)
    (by linarith [div_le_self (show (0:ℝ) ≤ 4*n by positivity) hh]) (by positivity)

theorem strict_improvement (hn : 2 ≤ n) (hd : 1/2 ≤ d) (hs : 0 < s) :
    factor n s * (2:ℝ)^((n:ℝ)⁻¹) * F d (shrink n*s) <
      (4*(1+4*n))^((n:ℝ)⁻¹) / shrink n * F ((2:ℝ)^((n:ℝ)⁻¹)*d) s := by
  have hq := shrink_pos hn
  have hv : 1 ≤ (2:ℝ)^((n:ℝ)⁻¹) := one_le_rpow (by norm_num) (by positivity)
  have he := F_strict hd (mul_pos hq hs).le (mul_lt_of_lt_one_left hs (shrink_lt hn))
  rw [mul_assoc]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_left he (by positivity : 0 < (2:ℝ)^((n:ℝ)⁻¹))).trans_le
      (F_enlarge hd hs hv)) (factor_pos hn s))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (basic_penalty hn s) hq.le)
      (F_pos (by nlinarith) hs.le).le)

open Lean in
run_cmd do
  for result in [``F_strict, ``F_enlarge, ``basic_penalty, ``strict_improvement] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
