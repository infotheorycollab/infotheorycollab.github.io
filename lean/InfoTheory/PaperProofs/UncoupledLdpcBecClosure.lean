import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsSpanningFamilies

/-! Exact endpoint closure for the BEC under the actual variable-node operation. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

/-- An independent fully erased observation contributes a constant output and
preserves either input-conditional law at a variable node. -/
theorem variableNode_binaryErasure_one {Y : Type*} [MeasurableSpace Y]
    (a : BinaryObservation Y) :
    a.variableNode (binaryErasure 1 (by norm_num)) =
      a.mapOutput (fun y => (y, (2 : Fin 3))) (by fun_prop) := by
  apply eq_of_laws
  · change a.plus.prod (ENNReal.ofReal (1 - 1) • Measure.dirac 0 +
      ENNReal.ofReal 1 • Measure.dirac 2) = _
    simp [mapOutput, Measure.prod_dirac]
  · change a.minus.prod (ENNReal.ofReal (1 - 1) • Measure.dirac 1 +
      ENNReal.ofReal 1 • Measure.dirac 2) = _
    simp [mapOutput, Measure.prod_dirac]

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``variableNode_binaryErasure_one] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
