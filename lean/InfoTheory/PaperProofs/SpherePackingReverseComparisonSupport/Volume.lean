import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Wallis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory

/-- Euclidean unit ball volume in dimension n, extended by v 0 = 1. -/
def v (n : ℕ) := (√π)^n / Gamma ((n:ℝ)/2 + 1)

theorem v_pos (n : ℕ) : 0 < v n := by
  exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))

theorem volume_ball (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r^n * v n := by
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (show 0 ≤ (√π)^n / Gamma ((n:ℝ)/2 + 1) from (v_pos n).le)]
  rfl

theorem v_step (n : ℕ) : v (n+2) = 2*π/((n:ℝ)+2) * v n := by
  unfold v
  push_cast
  rw [show ((n:ℝ)+2)/2 = n/2+1 by ring, Gamma_add_one (by positivity : (n:ℝ)/2+1 ≠ 0),
    pow_add, sq_sqrt pi_pos.le]
  field_simp

theorem v_ratio (n : ℕ) : v (n+1) = wallis (n+1) * v n := by
  induction n with
  | zero =>
    norm_num [v, wallis, integral_sin, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      Gamma_one_half_eq, Gamma_one]
    rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq]
    have h := Real.sqrt_pos_of_pos pi_pos
    field_simp
    <;> ring
  | succ n ih =>
    rw [v_step, ih, ← mul_assoc, mul_comm (wallis (n+1+1))]
    congr 1
    rw [div_eq_iff (by positivity)]
    have hh := wallis_product (n+1)
    push_cast at hh
    linear_combination -hh

theorem volume_normalization (m : ℕ) :
    v m / v (m+1) = ((m:ℝ)+1)*Z (m+1)/(2*π) := by
  rw [v_ratio, Z, Nat.add_sub_cancel, div_eq_div_iff
    (mul_pos (wallis_pos _) (v_pos _)).ne' (by positivity)]
  linear_combination -(v m) * wallis_product m

open Lean in
run_cmd do
  for result in [``v_pos, ``volume_ball, ``v_step, ``v_ratio, ``volume_normalization] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
