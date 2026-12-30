import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Exact rational logarithm certificates for the noisy-feedback tables.
An upper bound on log x is checked by a lower Taylor bound for exp at
one thirty-second of the proposed bound. All comparisons use ℚ. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Finset

def expLow (s : ℚ) : ℚ :=
  1+s+s^2/2+s^3/6+s^4/24+s^5/120+s^6/720+s^7/5040-s^8*9/322560

theorem expLow_le {s : ℚ} (hs : |s| ≤ 1) : (expLow s : ℝ) ≤ exp (s:ℝ) := by
  have h := (abs_le.mp (Real.exp_bound (x:=(s:ℝ)) (by exact_mod_cast hs)
    (show 0 < 8 by decide))).1
  rw [show |(s:ℝ)|^8 = (s:ℝ)^8 from Even.pow_abs (by decide) _] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold expLow
  push_cast
  linarith only [h]

def logCheck (x u : ℚ) : Bool :=
  let s := u/32
  let y := expLow s
  decide (0 < x ∧ |s| ≤ 1 ∧ 0 ≤ y ∧ x ≤ y^32)

theorem log_le {x u : ℚ} (h : logCheck x u = true) : log (x:ℝ) ≤ (u:ℝ) := by
  simp only [logCheck,decide_eq_true_eq] at h
  obtain ⟨hx,hs,hy,hle⟩ := h
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hx)]
  calc
    (x:ℝ) ≤ (expLow (u/32):ℝ)^32 := by exact_mod_cast hle
    _ ≤ exp ((u/32:ℚ):ℝ)^32 := pow_le_pow_left₀ (Rat.cast_nonneg.mpr hy) (expLow_le hs) _
    _ = exp (u:ℝ) := by
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring

end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Lean Elab Command InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate in
run_cmd do
  for result in #[``expLow_le,``log_le] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
