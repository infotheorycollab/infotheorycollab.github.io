import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedTargetQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedTargetError

/-! Soundness of the coded uniform target error at every rational sample. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem coded_target_uniform_error (T Y y N M : ℕ)
    (hT : 1 ≤ decodeBudgetRational T) (hy : 0 ≤ decodeBudgetRational y)
    (hyY : decodeBudgetRational y ≤ decodeBudgetRational Y) (hN : 0 < N)
    (hM : 2*(decodeBudgetRational T*decodeBudgetRational Y) ≤ ((M : ℚ)+1)^2) :
    |entropyTarget (decodeBudgetRational y : ℝ) -
      (decodeBudgetRational (codedTargetQuadrature (T,(y,(N,M)))) : ℝ)| ≤
        (decodeBudgetRational (codedTargetError (T,(Y,(N,M)))) : ℝ) := by
  rw [decode_codedTargetQuadrature, decode_codedTargetError]
  exact_mod_cast entropyTarget_rational_certificate_uniform hT hy hyY hN hM

run_cmd do
  for declaration in #[``coded_target_uniform_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
