import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainder
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorBulkFlatness

/-!
# The arbitrary fractional Poisson KKT remainder norm
-/

open MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- For the actual optimizer the bound holds on every fixed fractional
interior. The positive output weight must be bounded by `exp(κ B)` on the
bulk, by two on the finite boundary, and by `exp(-y/4)` above `4B`. -/
theorem weighted_poisson_kkt_remainder_norm (hρ : DigammaInfDivInput)
    {lam₀ a b : ℝ} (hlam : 0 ≤ lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ B₀ M κ : ℝ, 1 ≤ B₀ ∧ 0 < M ∧ 0 < κ ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A)
        (η : ℕ → ℝ),
        let B := A + lam₀
        (∀ y, 0 < η y) →
        (∀ y : ℕ, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B → η y ≤ Real.exp (κ * B)) →
        (∀ y : ℕ, (y : ℝ) ≤ 4 * B → ¬ (a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B) → η y ≤ 2) →
        (∀ y : ℕ, 4 * B < (y : ℝ) → η y ≤ Real.exp (-(y : ℝ) / 4)) →
        let W := fun y => Real.sqrt (η y * centralBinomWeight y) *
          ((∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput)
        let R := fun y => Real.sqrt (η y / centralBinomWeight y) * opt.logRatio y + c₀⁻¹ * W y
        Summable (fun y => W y ^ 2) ∧ Summable (fun y => R y ^ 2) ∧
        Real.sqrt (∑' y, R y ^ 2) ≤ (1 / (20 * c₀)) * Real.sqrt (∑' y, W y ^ 2) +
          M * B ^ (5 / 2 : ℝ) := by
  obtain ⟨B₁, M, κ, hB₁, hM, hκ, hnorm⟩ := weighted_poisson_kkt_remainder_norm_of_bulk_close hρ hlam ha hab hb
  obtain ⟨B₂, _, hflat⟩ := fractional_bulk_rescaled_ratio_eventually_le hρ hlam ha hab hb
    (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨max B₁ B₂, M, κ, hB₁.trans (le_max_left _ _), hM, hκ, ?_⟩
  intro A hA hB opt η B hη hbulk hbdy hhi
  exact hnorm hA ((le_max_left _ _).trans hB) opt η hη hbulk hbdy hhi
    (hflat hA ((le_max_right _ _).trans hB) opt)

run_cmd do
  let declaration := ``weighted_poisson_kkt_remainder_norm
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
