import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.StrictBudgetAcceptance
import Mathlib.Topology.Order.Basic

/-! Draft: strict finite budget tests eventually accept accurate enclosures. -/
open Filter Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- If both budget upper enclosures are simultaneously arbitrarily accurate
and rational budget approximations converge to a, some finite test passes. -/
theorem strict_certificate_exists {a V₀ V₂ : ℝ} (h₀ : V₀ < 1) (h₂ : V₂ < 4*a)
    (budgetApprox : ℕ → ℝ) (hbudget : Tendsto budgetApprox atTop (𝓝 a))
    (hbelow : ∀ m, budgetApprox m ≤ a)
    (upper₀ upper₂ : ℕ → ℝ)
    (happrox : ∀ η : ℝ, 0 < η → ∃ n, upper₀ n < V₀+η ∧ upper₂ n < V₂+η) :
    ∃ n m, upper₀ n < 1 ∧ upper₂ n < 4*budgetApprox m ∧ budgetApprox m ≤ a := by
  obtain ⟨η, hη, haccept⟩ := strict_budget_acceptance h₀ h₂
  obtain ⟨n, hn₀, hn₂⟩ := happrox η hη
  have hm : ∃ m, a-η/4 < budgetApprox m :=
    (hbudget.eventually (Ioi_mem_nhds (by linarith : a-η/4 < a))).exists
  obtain ⟨m, hm⟩ := hm
  obtain ⟨hpass₀, hpass₂⟩ := haccept (upper₀ n) (upper₂ n) (budgetApprox m) hn₀ hn₂ hm
  exact ⟨n,m,hpass₀,hpass₂,hbelow m⟩

run_cmd do
  for declaration in #[``strict_certificate_exists] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
