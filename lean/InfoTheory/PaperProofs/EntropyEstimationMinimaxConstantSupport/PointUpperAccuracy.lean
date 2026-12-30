import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetCertificate

/-! Accuracy of the computable absolute-value sample majorant. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executablePointError (l u r : ℚ) (a : List ℚ) (N n k : ℕ) : ℚ :=
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let A := computableFrequencyApprox p l u r N n
  let E := finiteCosineSampleError p l u r N n
  computableFrequencyError p l u r E N + |A| * (piUpperRational k-piLowerRational k)

theorem executable_point_upper_accuracy {l u r : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k) :
    (executablePointUpper l u r a N n k : ℝ) ≤
      |computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ)| +
        2*(executablePointError l u r a N n k : ℝ) := by
  have h := executable_point_enclosure hl hlu a hN n k hk (r := r)
  dsimp only at h
  unfold executablePointUpper executablePointError
  push_cast
  have ht := abs_sub_abs_le_abs_sub
    (((computableFrequencyApprox (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n /
       piLowerRational k : ℚ)) : ℝ)
    (computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ))
  rw [abs_sub_comm] at ht
  push_cast at ht h
  linarith

run_cmd do
  for declaration in #[``executablePointError, ``executable_point_upper_accuracy] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
