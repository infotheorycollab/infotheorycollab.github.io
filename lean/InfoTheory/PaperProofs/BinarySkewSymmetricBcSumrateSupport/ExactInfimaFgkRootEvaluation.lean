import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaConcreteRoots

/-! # Kernel evaluation of the two six-coordinate optimizer certificates -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
/-- The exact unweighted two-auxiliary root exists uniquely in the printed box. -/
theorem fgkOptimizerBox_exact_root :
    ∃! z, z ∈ optimizerBox fgkOptimizerCenter ∧ FGKStationarity 0 z = 0 := by
  apply fgkOptimizerBox_exact_root_of_certificate
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
/-- The exact tilted two-auxiliary root exists uniquely at the printed weight. -/
theorem fgkWeightedOptimizerBox_exact_root :
    ∃! z, z ∈ optimizerBox fgkWeightedOptimizerCenter ∧ FGKStationarity certifiedBsscLam z = 0 := by
  apply fgkWeightedOptimizerBox_exact_root_of_certificate
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkOptimizerBox_exact_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeightedOptimizerBox_exact_root] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
