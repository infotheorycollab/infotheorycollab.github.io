import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableStrictAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetLower

/-! Strict candidate acceptance for a fast rational name of the budget. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem named_budget_strict_acceptance {l u : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {A : ℝ} (hcomp : entropyBudgetComputable A)
    (hzero : (∫ r, |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 1)
    (htwo : (∫ r, r^2 * |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 4*A) :
    ∃ (name : ℕ → ℕ), Computable name ∧
      ∃ (R : ℚ) (N n k m : ℕ), 0 < R ∧ 0 < N ∧ 1 ≤ k ∧
        (executableBudgetUpper l u R a N n k 0 : ℝ) < 1 ∧
        (executableBudgetUpper l u R a N n k 2 : ℝ) < 4*(rationalBudgetLower name m : ℝ) ∧
        (rationalBudgetLower name m : ℝ) ≤ A := by
  obtain ⟨name, hname, hfast⟩ := hcomp
  obtain ⟨R,N,n,k,m,hR,hN,hk,h0,h2,hlow⟩ :=
    executable_strict_acceptance hl hlu a hzero htwo
      (fun m => (rationalBudgetLower name m : ℝ))
      (rationalBudgetLower_tendsto name hfast) (rationalBudgetLower_le name hfast)
  exact ⟨name,hname,R,N,n,k,m,hR,hN,hk,h0,h2,hlow⟩

run_cmd do
  for declaration in #[``named_budget_strict_acceptance] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
