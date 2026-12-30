import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- Each coordinate of the actual independent standard Gaussian block has
mean zero and second moment one, including the vacuous zero-dimensional case. -/
theorem standardBlockNoise_coordinate {n : ℕ} (i : Fin n) :
    let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    Integrable (fun x : Fin n → ℝ => x i) G ∧
    Integrable (fun x : Fin n → ℝ => (x i)^2) G ∧
    (∫ x : Fin n → ℝ, x i ∂G) = 0 ∧
    (∫ x : Fin n → ℝ, (x i)^2 ∂G) = 1 := by
  let γ := gaussianReal 0 1
  let G := Measure.pi (fun _ : Fin n => γ)
  have hp := measurePreserving_eval (fun _ : Fin n => γ) i
  have h1 : Integrable (fun x : ℝ => x) γ := IsGaussian.integrable_id
  have h2 : Integrable (fun x : ℝ => x^2) γ := (memLp_id_gaussianReal 2).integrable_sq
  have hmean : (∫ x : ℝ, x ∂γ) = 0 := integral_id_gaussianReal
  have hsq : (∫ x : ℝ, x^2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    have hm : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 1) := measurable_id.aemeasurable
    rw [variance_eq_integral hm, integral_id_gaussianReal] at h
    simpa [γ] using h
  have hi : Integrable (fun x : Fin n → ℝ => x i) G := by
    have hh : Integrable (fun x : ℝ => x) (G.map (Function.eval i)) := by rw [hp.map_eq]; exact h1
    exact (integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable hp.measurable.aemeasurable).1 hh
  have hs : Integrable (fun x : Fin n → ℝ => (x i)^2) G := by
    have hh : Integrable (fun x : ℝ => x^2) (G.map (Function.eval i)) := by rw [hp.map_eq]; exact h2
    exact (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) hp.measurable.aemeasurable).1 hh
  refine ⟨hi, hs, ?_, ?_⟩
  · have h := integral_map (μ := G) hp.measurable.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [hp.map_eq] at h
    exact h.symm.trans hmean
  · have h := integral_map (μ := G) hp.measurable.aemeasurable
      (f := fun x : ℝ => x^2) (by fun_prop)
    rw [hp.map_eq] at h
    exact h.symm.trans hsq

open Lean in
run_cmd do
  for decl in #[``standardBlockNoise_coordinate] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
