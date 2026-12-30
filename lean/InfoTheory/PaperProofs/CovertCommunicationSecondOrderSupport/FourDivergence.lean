import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FourRows

/-! Four-input example. Certified upper bounds for warden divergences by a finite logarithm expansion. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem fourWardenKL (i : Fin 4) :
    klNats (fourQ (some i)) (fourQ none) =
      ∑ z, (1+fourU i z)/3*log (1+fourU i z) := by
  rw [klNats_eq_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [if_neg (fourQ_pos _ _).not_ge]
  change (1+fourU i z)/3*log (((1+fourU i z)/3)/(1/3)) = _
  rw [show ((1+fourU i z)/3)/(1/3) = 1+fourU i z by ring]

private theorem logApprox (x : ℝ) (h : |x| < 1) :
    log (1-x) ≤ |x|^9/(1-|x|) - ∑ i ∈ range 8, x^(i+1)/(i+1) := by
  have he := (abs_le.mp (abs_log_sub_add_sum_range_le h 8)).2
  exact le_sub_iff_add_le'.mpr he

theorem fourWardenBits :
    klNats (fourQ (some 0)) (fourQ none) < 0.051*log 2 ∧
    klNats (fourQ (some 1)) (fourQ none) < 0.057*log 2 ∧
    klNats (fourQ (some 2)) (fourQ none) < 0.031*log 2 := by
  have h₁ := logApprox (-3/8) (by norm_num)
  have h₂ := logApprox (1/8) (by norm_num)
  have h₃ := logApprox (1/4) (by norm_num)
  have h₄ := logApprox (-1/8) (by norm_num)
  have h₅ := logApprox (3/8) (by norm_num)
  have h₆ := logApprox (-1/4) (by norm_num)
  norm_num [sum_range_succ] at h₁ h₂ h₃ h₄ h₅ h₆
  norm_num [fourWardenKL,Fin.sum_univ_succ,fourU]
  refine ⟨?_,?_,?_⟩ <;> linarith [log_two_gt_d9]

theorem fourWardenChi (i : Fin 4) (hi : i.val < 3) :
    klNats (fourQ (some i)) (fourQ none) ≤ (∑ z, (fourU i z)^2/3) ∧
    (∑ z, (fourU i z)^2/3) ≤ 7/96 ∧ 7/(96*log 2) < 0.11 := by
  have h : klNats (fourQ (some i)) (fourQ none) ≤ ∑ z, (1+fourU i z)/3*fourU i z := by
    rw [fourWardenKL]
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (fourQ_pos (some i) z).le
    have hp : 0 < (1+fourU i z)/3 := fourQ_pos (some i) z
    simpa using log_le_sub_one_of_pos (show 0 < 1+fourU i z by linarith)
  have h' : 7/(96*log 2) < 0.11 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [log_two_gt_d9]
  fin_cases i <;> norm_num at hi <;> norm_num [Fin.sum_univ_succ,fourU] at h h' ⊢ <;> exact ⟨h,h'⟩

end
open Lean in
run_cmd do
  for decl in [``fourWardenKL,
      ``fourWardenBits,
      ``fourWardenChi] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
