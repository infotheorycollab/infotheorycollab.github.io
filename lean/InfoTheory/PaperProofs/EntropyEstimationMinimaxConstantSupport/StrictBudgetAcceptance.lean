import Mathlib.Tactic

/-! Draft: strict budget margins survive sufficiently accurate upper bounds. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Two strict budget margins provide one tolerance that makes sufficiently
accurate upper certificates pass against a nearby lower budget approximation. -/
theorem strict_budget_acceptance {a V₀ V₂ : ℝ} (h₀ : V₀ < 1) (h₂ : V₂ < 4*a) :
    ∃ η : ℝ, 0 < η ∧ ∀ B₀ B₂ b : ℝ,
      B₀ < V₀+η → B₂ < V₂+η → a-η/4 < b →
      B₀ < 1 ∧ B₂ < 4*b := by
  let η : ℝ := min (1-V₀) (4*a-V₂)/4
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro B₀ B₂ b hB₀ hB₂ hb
  have hm₀ : 4*η ≤ 1-V₀ := by dsimp [η]; linarith [min_le_left (1-V₀) (4*a-V₂)]
  have hm₂ : 4*η ≤ 4*a-V₂ := by dsimp [η]; linarith [min_le_right (1-V₀) (4*a-V₂)]
  constructor <;> linarith

run_cmd do
  for declaration in #[``strict_budget_acceptance] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
