import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFlatKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- A triangular output with surjective diagonal maps and finite input/shift
moments has finite flattened Gaussian KL and all coordinate moments. -/
theorem triangularOutput_flat_bounds {k m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ t, Measurable (b t)) (hA : ∀ t, Function.Surjective (A t))
    (hmom : ∀ i t u a, Integrable (fun x => (x t u a)^2) (μ i))
    (hshift : ∀ t u a, Integrable (fun γ => (b t γ u a)^2)
      (Measure.pi (fun i => (layerLatentPast r (μ i) v t).fst))) :
    let V := (triangularOutputLaw r s (fun i => smoothedLayerLaw r (μ i) v) A b).map
      (layerTimeFlattenEquiv s m n).symm
    (∀ i, Integrable (fun x => (x i)^2) V) ∧
      klDiv V (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex s m n)) → ℝ) 1) ≠ ⊤ := by
  let T := triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) A b
  have hmap : Measurable (triangularOutput r s A b) := by
    have hAm (t : Fin n) : Measurable (A t) := (A t).continuous_of_finiteDimensional.measurable
    unfold triangularOutput layerRestriction
    fun_prop
  haveI : IsProbabilityMeasure T :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk hmap).aemeasurable).mpr inferInstance
  have hs (t : Fin n) := triangular_receiver_step_bounds r s μ v hv A b hb t (hA t)
    (fun i u a => hmom i t u a) (hshift t)
  have hh := dependent_layer_flat_marginal_bounds s m n T (fun t => (hs t).1) (fun t => (hs t).2)
  have hout : T.snd = triangularOutputLaw r s (fun i => smoothedLayerLaw r (μ i) v) A b := by
    unfold T triangularReceiverJoint triangularOutputLaw Measure.snd
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hmap)]
    rfl
  rw [hout] at hh
  exact hh

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``triangularOutput_flat_bounds).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "triangularOutput_flat_bounds depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
