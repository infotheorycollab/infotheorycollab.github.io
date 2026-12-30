import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LimitRoot
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticPotential

/-! Analyticity of every finite normalized iterate wherever the energy estimate holds. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]
variable {K : ℂ → α → α → ℂ} {z : ℂ}

omit [Nonempty α] in
theorem analytic_uniform {f : ℂ → α → ℂ} (hf : ∀ i, AnalyticAt ℂ (fun w => f w i) z) :
    AnalyticAt ℂ (fun w => uniform (f w)) z := by
  unfold uniform
  exact (Finset.analyticAt_fun_sum univ (fun i _ => hf i)).div_const

variable (hk : ∀ i j, AnalyticAt ℂ (fun w => K w i j) z)
include hk

omit [Nonempty α] in
theorem analytic_action {f : ℂ → α → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun w => f w i) z) (j : α) :
    AnalyticAt ℂ (fun w => action (K w) (f w) j) z :=
  analytic_uniform (f := fun w i => K w j i * f w i) (fun i => (hk j i).mul (hf i))

omit [Nonempty α] in
theorem analytic_multiplier {f : ℂ → α → ℂ} (hf : ∀ i, AnalyticAt ℂ (fun w => f w i) z) :
    AnalyticAt ℂ (fun w => multiplier (K w) (f w)) z :=
  analyticAt_const.add (analytic_uniform (f := fun w => action (K w) (f w))
    (analytic_action hk hf))

theorem analytic_iter (h : energy (K z) ≤ (1/32:ℝ)^2) (n : ℕ) (i : α) :
    AnalyticAt ℂ (fun w => iter (K w) n i) z := by
  induction n generalizing i with
  | zero => exact analyticAt_const
  | succ n ih =>
    have ha := analytic_action hk (f := fun w => iter (K w) n) ih i
    have hb := analytic_multiplier hk (f := fun w => iter (K w) n) ih
    simp only [iter,advance]
    exact ((analyticAt_const (v := (1:ℂ))).add ha).div hb (multiplier_ne h (iter_bound h n))

open Lean in
run_cmd do
  for nm in #[``analytic_uniform,``analytic_action,``analytic_multiplier,``analytic_iter] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
