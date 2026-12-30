import InfoTheory.PaperProofs.UncoupledLdpcBecClosure

open MeasureTheory Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

def erasureCollapse (z : Fin 3 × Fin 3) : Fin 3 := if z.1 = 2 then z.2 else z.1

theorem variable_bec_half_collapse :
    ((binaryErasure (1 / 2) (by norm_num)).variableNode
      (binaryErasure (1 / 2) (by norm_num))).mapOutput erasureCollapse
      (measurable_of_countable _) = binaryErasure (1 / 4) (by norm_num) := by
  apply eq_of_laws
  all_goals
    simp [mapOutput, variableNode, binaryErasure, Measure.add_prod, Measure.prod_add,
      Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.dirac_prod_dirac, smul_smul]
    simp only [Measure.map_add _ _ (measurable_of_countable _),
      Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_dirac' (measurable_of_countable _), erasureCollapse]
    norm_num
    have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hthree : ENNReal.ofReal (3 / 4) = (3 : ℝ≥0∞) / 4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [hhalf, hthree]
    rw [← add_assoc]
    simp only [← add_smul]
    have hquarter : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      have hh : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
      rw [← hh]
      exact (ENNReal.mul_inv (a := 2) (b := 2)
        (by left; norm_num) (by left; norm_num)).symm
    rw [hquarter]
    have h3 : (3 : ℝ≥0∞) = 1 + 1 + 1 := by norm_num
    rw [div_eq_mul_inv, h3]
    simp [add_mul, add_assoc]

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``variable_bec_half_collapse] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
