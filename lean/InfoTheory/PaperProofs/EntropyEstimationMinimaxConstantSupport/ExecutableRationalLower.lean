import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveRationalEnclosure
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableLowerCertificate

/-! Fully rational lower certificates for the finite-budget constant. -/
open MeasureTheory Set Polynomial Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executableObjectiveLower (l u : ℚ) (coeffs : List ℚ) (N : ℕ) : ℚ :=
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList coeffs)
  objectiveRationalApprox p l u N-objectiveRationalError p l u N

theorem executable_rational_lower_certificate {a : ℝ} (ha : 0 ≤ a) {l u R : ℚ}
    (hl : 1 < l) (hlu : l ≤ u) (hR : 0 < R) (coeffs : List ℚ)
    {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k)
    (hMass : (executableBudgetUpper l u R coeffs N n k 0 : ℝ) ≤ 1)
    (hMoment : (executableBudgetUpper l u R coeffs N n k 2 : ℝ) ≤ 4*a) :
    (executableObjectiveLower l u coeffs N : ℝ) ≤ entropyApproximationConstant a := by
  have h := executable_budget_implies_lower_bound ha hl hlu hR coeffs hN n k hk hMass hMoment
  have he := objective_rational_enclosure (le_of_lt hl) hlu coeffs hN
  dsimp only at he
  unfold executableObjectiveLower
  push_cast
  have := (abs_le.mp he).1
  linarith

run_cmd do
  for declaration in #[``executableObjectiveLower, ``executable_rational_lower_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
