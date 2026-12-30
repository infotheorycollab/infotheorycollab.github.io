import InfoTheory.PaperProofs.UncoupledLdpcBecRebuildKernel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

/-- The reconstruction kernel reproduces both conditional laws of the paired
variable-node observation. -/
theorem halfRebuild_recovers :
    (binaryErasure (1 / 4) (by norm_num)).DegradesTo
      ((binaryErasure (1 / 2) (by norm_num)).variableNode
        (binaryErasure (1 / 2) (by norm_num))) := by
  refine ⟨halfRebuild, halfRebuild_markov, ?_, ?_⟩
  all_goals
    ext t ht
    rw [Measure.bind_apply ht halfRebuild.measurable.aemeasurable]
    simp [binaryErasure, variableNode, halfRebuild, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, Measure.add_prod, Measure.prod_add,
      Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac,
      smul_smul, Measure.dirac_apply' _ ht]
    norm_num
    have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hthree : ENNReal.ofReal (3 / 4) = (3 : ℝ≥0∞) / 4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hquarter : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      have hh : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
      rw [← hh]
      exact (ENNReal.mul_inv (a := 2) (b := 2)
        (by left; norm_num) (by left; norm_num)).symm
    have htri : (3 : ℝ≥0∞) * 3⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hsum (x : ℝ≥0∞) : 3⁻¹ * x + 3⁻¹ * x + 3⁻¹ * x = x := by
      rw [← add_mul, ← add_mul]
      have ht : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 1 := by
        have hh : (3 : ℝ≥0∞) = 1 + 1 + 1 := by norm_num
        calc
          _ = (1 + 1 + 1 : ℝ≥0∞) * 3⁻¹ := by simp [add_mul]
          _ = 3 * (3 : ℝ≥0∞)⁻¹ := by rw [← hh]
          _ = 1 := htri
      rw [ht, one_mul]
    have hpart : ((3 : ℝ≥0∞) / 4) * 3⁻¹ = 4⁻¹ := by
      rw [div_eq_mul_inv]
      calc
        _ = (3 * (3 : ℝ≥0∞)⁻¹) * 4⁻¹ := by ac_rfl
        _ = _ := by rw [htri, one_mul]
    rw [hhalf, hthree]
    simp only [hsum, mul_add, ← mul_assoc, hpart, hquarter]
    simp only [add_assoc, add_left_comm]

theorem half_variable_equivalence :
    let a := (binaryErasure (1 / 2) (by norm_num)).variableNode
      (binaryErasure (1 / 2) (by norm_num))
    let b := binaryErasure (1 / 4) (by norm_num)
    a.DegradesTo b ∧ b.DegradesTo a := by
  refine ⟨?_, halfRebuild_recovers⟩
  refine ⟨Kernel.deterministic erasureCollapse (measurable_of_countable _),
    inferInstance, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map (measurable_of_countable _)]
    exact congrArg BinaryObservation.plus variable_bec_half_collapse
  · rw [Measure.deterministic_comp_eq_map (measurable_of_countable _)]
    exact congrArg BinaryObservation.minus variable_bec_half_collapse

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``halfRebuild_recovers, ``half_variable_equivalence] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
