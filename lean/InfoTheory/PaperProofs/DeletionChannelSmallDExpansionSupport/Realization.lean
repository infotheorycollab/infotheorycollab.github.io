import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Output
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealDisk

/-! Realization in Lemma 2(2) for the actual potential from the deletion
channel. The entropy-rate estimate is a separate claim. -/
noncomputable section
open Real Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset

theorem realization_small {L : ℕ} {d : ℝ} (hl : 6 ≤ L) (h₀ : 0 ≤ d)
    (hd : d ≤ (1/1000000:ℝ) / (L * log L)) :
    let D := 72 * d * log L
    let t := -d / (1-d)
    ∃ (lam : ℝ) (r : Word (7*L) → ℝ) (pi : Word (7*L) → ℝ),
      let p := doob shift (base (V L d)) lam r
      let F := letter shift p
      let μ := cyl pi (inverseLetters F t)
      0 < lam ∧ (∀ i, 0 < r i) ∧ transition shift (base (V L d)) *ᵥ r = lam • r ∧
      (exp (-D) ≤ lam ∧ lam ≤ exp D) ∧
      (∀ i, 0 < pi i) ∧ mass pi = 1 ∧ pi ᵥ* transition shift p = pi ∧
      (∀ i, ∑ j, transition shift p i j = 1) ∧
      Consistent μ ∧ (∀ w, 0 < μ w) ∧ thin μ d = cyl pi F ∧
      ∀ w : List Bool, w.length ≤ 7*L → μ w ≤ 9/8 * weight w := by
  obtain ⟨h₁,hD,hV,hs,ht⟩ := real_disk hl h₀ hd
  exact perron_output (by omega) hD hV hs h₀ h₁ rfl ht

open Lean in
run_cmd do
  for ax in ← collectAxioms ``realization_small do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
