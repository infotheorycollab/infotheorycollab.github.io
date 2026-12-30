import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Localization
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PerronMatch

/-! Lemma 2, with the same positive eigenvalue in the realization and capacity estimates. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset Matrix

theorem inverse_thinning_approximation :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ ∀ L : ℕ, 1000 ≤ L →
      (∀ d : ℂ, ‖d‖ ≤ b / L → ∀ y : ℕ → Bool,
        ‖potential L y d‖ ≤ 72 * ‖d‖ * log L ∧
        ‖gapSum (tilt d) (sampledReward L y d) -
          truncateGaps (tilt d) (sampledReward L y d) L‖ ≤ 72 / 2^L) ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ b / (L * log L) →
        ∃ (lam : ℝ) (r pi : Word (7*L) → ℝ),
          let p := doob shift (base (V L d)) lam r
          let F := letter shift p
          let μ := cyl pi (inverseLetters F (-d/(1-d)))
          0 < lam ∧ (∀ i, 0 < r i) ∧ transition shift (base (V L d)) *ᵥ r = lam • r ∧
          (∀ i, 0 < pi i) ∧ mass pi = 1 ∧ pi ᵥ* transition shift p = pi ∧
          (∀ i, ∑ j, transition shift p i j = 1) ∧
          Consistent μ ∧ (∀ w, 0 < μ w) ∧ thin μ d = cyl pi F ∧
          |excess d - pressure lam d| ≤ C * exp (-c*L)) := by
  obtain ⟨b,c,C,hb,hc,hC,ha⟩ := capacity_approx
  refine ⟨min b (1/1000000),c,C,by positivity,hc,hC,?_⟩
  intro L hl
  have hl' : 6 ≤ L := by omega
  constructor
  · intro d hd y
    exact potential_bounds hl' (hd.trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (by norm_num)) (Nat.cast_nonneg L))) y
  intro d hd hu
  have hp : 0 ≤ (L:ℝ) * log L :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (show 1 ≤ L by omega)))
  obtain ⟨lam,r,pi,hlam,hr,he,_,hpi,h1,h2,h3,h4,h5,h6,_⟩ :=
    realization_small hl' hd (hu.trans (div_le_div_of_nonneg_right (min_le_right _ _) hp))
  obtain ⟨t,s,_,hs,ht,hbound⟩ :=
    ha L hl d hd (hu.trans (div_le_div_of_nonneg_right (min_le_left _ _) hp))
  have hw := transition_nonneg shift (p := base (V L d))
    (by intro i a; unfold base; positivity)
  have heq : lam = t := le_antisymm (positive_root_le hw hr hs he ht)
    (positive_root_le hw hs hr ht he)
  refine ⟨lam,r,pi,hlam,hr,he,hpi,h1,h2,h3,h4,h5,h6,?_⟩
  rw [heq]
  exact hbound

open Lean in
run_cmd do
  for nm in #[``inverse_thinning_approximation] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
