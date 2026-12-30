import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RewardMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SlopeError
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealApprox

/-! Uniform localization and the capacity approximation without localization hypotheses. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset Matrix

theorem localization : Localization := by
  refine ⟨1/2000,200,1/4000,by norm_num,by norm_num,by norm_num,?_⟩
  intro L hl d hd hu X
  rw [X.reward_mean,show -(1/2000:ℝ)*L = -(L:ℝ)/2000 by ring]
  exact X.slope_error hd hu hl

theorem capacity_approx :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
      ∀ L : ℕ, 1000 ≤ L → ∀ d : ℝ, 0 ≤ d → d ≤ b / (L * log L) →
        ∃ (lam : ℝ) (r : Word (7*L) → ℝ), 0 < lam ∧ (∀ i, 0 < r i) ∧
          transition shift (base (V L d)) *ᵥ r = lam • r ∧
          |excess d - pressure lam d| ≤ C * exp (-c*L) :=
  capacity_approx_of_localization localization

open Lean in
run_cmd do
  for nm in #[``localization,``capacity_approx] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
