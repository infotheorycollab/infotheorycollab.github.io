import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatLinearMap
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem vectorGaussian_scale_half (d : ℕ) :
    (vectorGaussian (0 : Fin d → ℝ) 1).map (fun x => (1/2 : ℝ) • x) =
      vectorGaussian (0 : Fin d → ℝ) (1/4) := by
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x i => (1/2 : ℝ) * x i) =
    Measure.pi (fun _ : Fin d => gaussianReal 0 (1/4))
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun _ : Fin d => fun x : ℝ => (1/2 : ℝ) * x) (fun _ => (by fun_prop : Measurable (fun x : ℝ => (1/2 : ℝ) * x)).aemeasurable)
  rw [h]
  congr 1
  funext i
  convert gaussianReal_map_const_mul (μ := 0) (v := 1) (1/2 : ℝ) using 1 <;> norm_num
  congr 1

open Lean in
run_cmd do
  for decl in #[``vectorGaussian_scale_half] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
