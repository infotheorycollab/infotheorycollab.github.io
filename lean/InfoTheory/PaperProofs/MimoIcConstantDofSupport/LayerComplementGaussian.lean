import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerComplementVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Independent standard Gaussian quadratures remain independent standard
Gaussian layer and complement coordinates under the splitting permutation. -/
theorem layerComplementSplit_gaussian (u : ℕ → ℕ) (L c : ℕ) :
    (Measure.pi (fun _ : (layerFrameIndex u L × Fin 2) ⊕ (Fin c × Fin 2) => gaussianReal 0 1)).map
      (layerComplementSplit u L c) =
    (Measure.pi (fun i : Fin L => vectorGaussian (0 : Fin (u i.val*2) → ℝ) 1)).prod
      (vectorGaussian (0 : Fin (c*2) → ℝ) 1) := by
  let A := layerFrameIndex u L × Fin 2
  let B := Fin c × Fin 2
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => ℝ)
  let f := layerVolumeReindex u L
  let g : (B → ℝ) → (Fin (c*2) → ℝ) := fun x a => x (finProdFinEquiv.symm a)
  have hf : Measurable f := by unfold f layerVolumeReindex; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hs : (Measure.pi (fun _ : A ⊕ B => gaussianReal 0 1)).map e =
      (Measure.pi (fun _ : A => gaussianReal 0 1)).prod (Measure.pi (fun _ : B => gaussianReal 0 1)) := by
    exact (measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => gaussianReal 0 1)).map_eq
  have hfmap : (Measure.pi (fun _ : A => gaussianReal 0 1)).map f =
      Measure.pi (fun i : Fin L => vectorGaussian (0 : Fin (u i.val*2) → ℝ) 1) := by
    exact layerGaussian_reindex 1
  have hgmap : (Measure.pi (fun _ : B => gaussianReal 0 1)).map g =
      vectorGaussian (0 : Fin (c*2) → ℝ) 1 := by
    unfold vectorGaussian
    simp only [Pi.zero_apply]
    have h := Measure.pi_map_piCongrLeft (finProdFinEquiv (m := c) (n := 2))
      (fun _ : Fin (c*2) => gaussianReal 0 1)
    convert h using 1
    congr 1
    funext x a
    simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm := Measure.map_prod_map (Measure.pi (fun _ : A => gaussianReal 0 1))
    (Measure.pi (fun _ : B => gaussianReal 0 1)) hf hg
  rw [hfmap,hgmap] at hm
  rw [hm, ← hs, Measure.map_map (hf.prodMap hg) e.measurable]
  rfl
open Lean in
run_cmd do
  for decl in #[``layerComplementSplit_gaussian] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
