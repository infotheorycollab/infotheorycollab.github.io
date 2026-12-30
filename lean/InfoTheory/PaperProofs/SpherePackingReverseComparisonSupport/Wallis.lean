import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-! Wallis normalization in colatitude coordinates. -/

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real intervalIntegral

def wallis (m : ℕ) := ∫ x in (0:ℝ)..π, sin x ^ m
def Z (n : ℕ) := wallis (n-1)

theorem wallis_pos (m : ℕ) : 0 < wallis m := integral_sin_pow_pos m

theorem wallis_step (m : ℕ) : wallis (m+2) = ((m:ℝ)+1)/(m+2) * wallis m := by
  unfold wallis
  rw [integral_sin_pow m]
  simp

theorem wallis_product (m : ℕ) :
    ((m:ℝ)+1) * wallis m * wallis (m+1) = 2*π := by
  induction m with
  | zero => simp [wallis, integral_sin]; ring
  | succ m ih =>
    rw [wallis_step]
    push_cast
    rw [← ih]
    field_simp
    <;> ring

theorem wallis_strict (m : ℕ) : wallis (m+1) < wallis m := by
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
    (continuous_sin.pow _).continuousOn (continuous_sin.pow _).continuousOn
  · intro x hx
    exact pow_le_pow_of_le_one (sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩)
      (sin_le_one x) (Nat.le_succ m)
  · refine ⟨π/6, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    change Real.sin (π/6) ^ (m+1) < Real.sin (π/6) ^ m
    rw [Real.sin_pi_div_six, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

theorem normalization {n : ℕ} (hn : 2 ≤ n) :
    √(2*π/n) < Z n ∧ Z n < √(2*π/((n:ℝ)-1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  simp only [Z, Nat.add_sub_cancel, show m+2-1=m+1 by omega]
  push_cast
  have hp := wallis_pos (m+1)
  constructor
  · rw [sqrt_lt' hp, div_lt_iff₀ (by positivity)]
    have he := wallis_product (m+1)
    push_cast at he
    rw [← he]
    have h := mul_lt_mul_of_pos_left (wallis_strict (m+1)) hp
    nlinarith [mul_lt_mul_of_pos_left h (by positivity : 0 < (m:ℝ)+2)]
  · rw [lt_sqrt hp.le, lt_div_iff₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])]
    rw [← wallis_product m]
    have h := mul_lt_mul_of_pos_right (wallis_strict m) hp
    nlinarith [mul_lt_mul_of_pos_left h (by positivity : 0 < (m:ℝ)+1)]


def slice (m : ℕ) (x : ℝ) := (√(1 - x^2))^m

theorem slice_cont (m : ℕ) : Continuous (slice m) := by
  unfold slice
  fun_prop

theorem slice_integral (m : ℕ) :
    (∫ x in (-1:ℝ)..1, slice m x) = wallis (m+1) := by
  have hh := integral_comp_mul_deriv (a:=0) (b:=π) (f:=Real.cos) (f':=fun x => -sin x)
    (fun x _ => Real.hasDerivAt_cos x) continuous_sin.neg.continuousOn (slice_cont m)
  rw [cos_zero, cos_pi, integral_symm (-1) 1] at hh
  rw [← neg_inj, ← hh, wallis, ← integral_neg]
  apply integral_congr
  intro x hx
  rw [Set.uIcc_of_le pi_pos.le] at hx
  simp only [Function.comp_apply, slice]
  rw [← sin_sq x, sqrt_sq (sin_nonneg_of_mem_Icc hx), pow_succ, mul_neg]

open Lean in
run_cmd do
  for result in [``wallis_pos, ``wallis_step, ``wallis_product, ``wallis_strict, ``normalization, ``slice_cont, ``slice_integral] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
