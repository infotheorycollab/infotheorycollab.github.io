import Mathlib.Analysis.Complex.LocallyUniformLimit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticIteration

/-! The uniformly convergent power iteration gives an analytic branch of the normalized eigenvalue. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]
variable {K : ℂ → α → α → ℂ} {s : Set ℂ}
variable (hs : IsOpen s) (hk : ∀ z ∈ s, ∀ i j, AnalyticAt ℂ (fun w => K w i j) z)
variable (h : ∀ z ∈ s, energy (K z) ≤ (1/32:ℝ)^2)
include hs hk h

theorem analytic_limitVector (i : α) :
    AnalyticOnNhd ℂ (fun z => limitVector (K z) i) s := by
  apply DifferentiableOn.analyticOnNhd _ hs
  apply (uniform_limit K h i).tendstoLocallyUniformlyOn.differentiableOn _ hs
  exact Filter.Eventually.of_forall (fun n z hz =>
    (analytic_iter (hk z hz) (h z hz) n i).differentiableAt.differentiableWithinAt)

theorem analytic_root : AnalyticOnNhd ℂ (fun z => root (K z)) s := by
  intro z hz
  exact analytic_multiplier (hk z hz) (f := fun w => limitVector (K w))
    (fun i => analytic_limitVector hs hk h i z hz)

open Lean in
run_cmd do
  for nm in #[``analytic_limitVector,``analytic_root] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
