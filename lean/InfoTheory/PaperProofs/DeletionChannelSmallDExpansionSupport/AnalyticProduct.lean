import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TaylorBounds
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Binomial Leibniz formula in the normalized complex Taylor coefficient convention. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey

variable {f g : ℂ → ℂ}

theorem coeff_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    coefficient (f+g) m = coefficient f m + coefficient g m := by
  simp only [coefficient,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem coeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    coefficient (f*g) m =
      ∑ k ∈ range (m+1), coefficient f k * coefficient g (m-k) := by
  rw [coefficient,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh : (m.choose k:ℂ) * k.factorial * (m-k).factorial = m.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hz : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hu : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hv : ((m-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold coefficient
  field_simp
  rw [← hh]
  ring

open Lean in
run_cmd do
  for nm in #[``coeff_add,``coeff_mul] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
