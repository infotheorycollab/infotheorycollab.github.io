import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- Finite raw total power implies finite raw second moment of every
coordinate, without any centering assumption. -/
theorem blockPower_coordinate_integrable {n : ℕ} (μ : Measure (Fin n → ℝ))
    (hμ : Integrable blockPower μ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => (x i)^2) μ := by
  apply hμ.mono' (show AEStronglyMeasurable (fun x : Fin n → ℝ => (x i)^2) μ from
    (show Measurable (fun x : Fin n → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold blockPower
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

open Lean in
run_cmd do
  for decl in #[``blockPower_coordinate_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
