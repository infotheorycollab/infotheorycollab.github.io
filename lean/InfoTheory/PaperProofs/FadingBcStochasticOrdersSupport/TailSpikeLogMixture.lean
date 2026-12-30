import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The log-likelihood of the binary tail gate is a bounded perturbation
of a positive part. -/

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The additive error incurred when replacing the log of the posterior
mixture by the positive part of its rare-component log-likelihood. -/
theorem tail_spike_log_mixture_error {α x : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1/2) :
    |Real.log (1-α+Real.exp x) - max x 0| ≤ Real.log 2 := by
  have hpos : 0 < 1-α+Real.exp x := by linarith [Real.exp_pos x]
  have hmax₁ : 1 ≤ Real.exp (max x 0) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  have hmax₂ : Real.exp x ≤ Real.exp (max x 0) :=
    Real.exp_le_exp.mpr (le_max_left _ _)
  have hu : Real.log (1-α+Real.exp x) ≤ max x 0 + Real.log 2 := by
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  have hl₁ : x ≤ Real.log (1-α+Real.exp x) := by
    apply (Real.le_log_iff_exp_le hpos).mpr
    linarith
  have hl₂ : -Real.log 2 ≤ Real.log (1-α+Real.exp x) := by
    rw [Real.le_log_iff_exp_le hpos, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith [Real.exp_pos x]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · have h := max_le (show x ≤ Real.log (1-α+Real.exp x) + Real.log 2 by linarith)
      (show 0 ≤ Real.log (1-α+Real.exp x) + Real.log 2 by linarith)
    linarith
  · linarith

/-- Scaling the mixture log-likelihood by a positive normalizer preserves
the approximation, with error controlled by the log-likelihood of the
rare component. -/
theorem tail_spike_normalized_log_mixture_error {α c r D z : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1/2) (hc : 0 < c) (hr : 0 < r) (hD : 0 < D) :
    |Real.log (1-α+c*r)/D - max z 0| ≤
      Real.log 2 / D + |(Real.log c + Real.log r)/D-z| := by
  let x := Real.log (c*r)
  have h := tail_spike_log_mixture_error (x := x) hα₀ hα₁
  rw [show Real.exp x = c*r from Real.exp_log (mul_pos hc hr)] at h
  have hmax : max x 0 / D = max (x/D) 0 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (div_nonpos_of_nonpos_of_nonneg hx hD.le), zero_div]
    · rw [max_eq_left hx, max_eq_left (div_nonneg hx hD.le)]
  have hscale : |Real.log (1-α+c*r)/D - max (x/D) 0| ≤ Real.log 2 / D := by
    rw [← hmax, ← sub_div, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right h hD.le
  calc
    _ ≤ |Real.log (1-α+c*r)/D - max (x/D) 0| + |max (x/D) 0 - max z 0| := by
      rw [← show Real.log (1-α+c*r)/D - max (x/D) 0 +
        (max (x/D) 0 - max z 0) = Real.log (1-α+c*r)/D-max z 0 by ring]
      exact abs_add_le _ _
    _ ≤ Real.log 2 / D + |(Real.log c + Real.log r)/D-z| := by
      refine add_le_add hscale ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_)
      rw [show x = Real.log c + Real.log r from Real.log_mul hc.ne' hr.ne']

open Lean in
run_cmd do
  for result in #[``tail_spike_log_mixture_error, ``tail_spike_normalized_log_mixture_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
