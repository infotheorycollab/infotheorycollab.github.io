import InfoTheory.PaperProofs.UncoupledLdpcBecInterior

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

/-- Conditional reconstruction of the two observations from their collapsed
BEC output. -/
noncomputable def halfRebuild : Kernel (Fin 3) (Fin 3 × Fin 3) where
  toFun := fun s => (1 / 3 : ℝ≥0∞) • Measure.dirac (s,s) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (s,2) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (2,s)
  measurable' := measurable_of_countable _

theorem halfRebuild_markov : IsMarkovKernel halfRebuild := by
  constructor
  intro s
  constructor
  simp only [halfRebuild, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem, mem_univ, smul_eq_mul, mul_one,
    div_eq_mul_inv, one_mul]
  have h : (3 : ℝ≥0∞) = 1 + 1 + 1 := by norm_num
  have hh := ENNReal.mul_inv_cancel (a := 3) (by norm_num) (by norm_num)
  calc
    _ = (1 + 1 + 1 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by simp [add_mul]
    _ = 3 * (3 : ℝ≥0∞)⁻¹ := by rw [← h]
    _ = 1 := hh

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``halfRebuild_markov] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
