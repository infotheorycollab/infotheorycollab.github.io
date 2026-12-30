import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.StrictCertificateExistence

/-! Draft: strict feasible candidates have accepted executable budget bounds. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem executable_strict_acceptance {l u : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {A : ℝ}
    (hzero : (∫ r, |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 1)
    (htwo : (∫ r, r^2 * |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 4*A)
    (lower : ℕ → ℝ) (hlower : Tendsto lower atTop (𝓝 A)) (hbelow : ∀ m, lower m ≤ A) :
    ∃ (R : ℚ) (N n k m : ℕ), 0 < R ∧ 0 < N ∧ 1 ≤ k ∧
      (executableBudgetUpper l u R a N n k 0 : ℝ) < 1 ∧
      (executableBudgetUpper l u R a N n k 2 : ℝ) < 4*lower m ∧ lower m ≤ A := by
  obtain ⟨η, hη, haccept⟩ := strict_budget_acceptance hzero htwo
  obtain ⟨R,hR,N,hN,n,k,hk,h0,h2⟩ := executable_budgets_arbitrarily_precise hl hlu a hη
  have hm : ∃ m, A-η/4 < lower m :=
    (hlower.eventually (Ioi_mem_nhds (by linarith : A-η/4 < A))).exists
  obtain ⟨m, hm⟩ := hm
  obtain ⟨hpass0,hpass2⟩ := haccept _ _ _ h0 h2 hm
  exact ⟨R,N,n,k,m,hR,hN,hk,hpass0,hpass2,hbelow m⟩

run_cmd do
  for declaration in #[``executable_strict_acceptance] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
