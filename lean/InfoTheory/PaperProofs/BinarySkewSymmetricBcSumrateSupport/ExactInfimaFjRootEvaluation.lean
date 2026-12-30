import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaConcreteRoots

/-! # Kernel evaluation of the four-coordinate optimizer certificate -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem fjRootIntervalEvaluation :
    RootIntervalCertificate fjRootExpressions fjPreconditionerNumerators fjRationalCenter := by
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

/-- The exact four-dimensional Krawczyk root exists uniquely in the printed box. -/
theorem fjOptimizerBox_exact_root :
    ∃! z, z ∈ optimizerBox fjOptimizerCenter ∧ FJStationarity z = 0 :=
  fjOptimizerBox_exact_root_of_certificate fjRootIntervalEvaluation

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjOptimizerBox_exact_root
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
