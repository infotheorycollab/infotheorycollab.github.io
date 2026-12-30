import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoReceiverComparisonCore
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalProjectedFlatKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveCrossCongruence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalOperationalDoF
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module Matrix Configuration
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 256
/-- The physical flag receiver entropy comparison, uniformly over code length and codebook. -/
theorem flag_receiver_entropy_comparison {K M N : ℕ} : FlagReceiverEntropyComparison K M N := by
  intro Hc Hd L v F Φ δ hK hLayers hglobal hmΦ hδ hpsd
  let p := reverseHullLower L v
  let q := reverseHullUpper L v
  have hstart : (v 0).1.val = 0 := by rw [hLayers.start]; rfl
  have hend : (v L).1.val = M := by rw [hLayers.finish]; rfl
  have hx : ∀ i < L, (v i).1.val ≤ (v (i+1)).1.val := by
    intro i hi
    exact (hLayers.increasing i hi).le
  obtain ⟨Ψ, Φ', hΨ, hspan, hΦ', hmΨ, hmΦ'⟩ := reverse_hull_frames v F hstart hend hx
  have hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0 := by
    intro j t a b
    simpa using hglobal j ⟨t,a⟩ ⟨t,b⟩
  let r := ∑ t : Fin L, flagOutputWidth p q t.val * 2
  let C : ℝ := (r : ℝ) * (Real.log (2*Real.pi)/2 + (1/4 : ℝ)/2) -
    (mimoQuadratureCount N : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(1/4 : ℝ)))⁻¹))
  refine ⟨C, ?_⟩
  intro n code j
  obtain ⟨B,hcard,hF⟩ := receive_full_frame_orthonormal F Φ hmΦ hΦ j
  let e := (Fintype.equivFin (layerFrameIndex (flagOutputWidth p q) L ⊕
    Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)))).trans (finCongr hcard)
  let H := (splitChannel K M N).symm (Hc,Hd)
  let w := fun t => flagOutputWidth p q t*2
  let P := (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q)
    (crossMaps Hc) Φ j (δ^2) (mimoCodeUserLaw code)).snd
  have hp := physical_projected_flat_bounds F hK Ψ Φ hΨ hspan hΦ hmΨ hmΦ (δ^2) (by positivity)
    (mimoCodeUserLaw code) (fun i t a => codeInputLaw_coordinate_integrable code i _ t a) j
  haveI : IsProbabilityMeasure P := by
    dsimp [P,physicalCrossOutputLaw,Measure.snd]
    apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    apply Measurable.aemeasurable
    unfold realFrame
    fun_prop
  haveI : IsProbabilityMeasure (P.map (layerTimeFlattenEquiv w n L).symm) :=
    (Measure.isProbabilityMeasure_map_iff (layerTimeFlattenEquiv w n L).symm.measurable.aemeasurable).mpr inferInstance
  let c := receiveOutputCast w n L
  have hc : Measurable c := c.toLinearMap.toContinuousLinearMap.measurable
  have hcast := klDiv_map_le (P.map (layerTimeFlattenEquiv w n L).symm)
    (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex w n L)) → ℝ) 1) hc
  rw [receiveOutputCast_gaussian] at hcast
  have hkl : klDiv ((P.map (layerTimeFlattenEquiv w n L).symm).map c)
      (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := ne_top_of_le_ne_top hp.2 hcast
  have hlaw := receiveUniformLinear_physical_law Φ j B e code H δ
  rw [physicalCrossOutputLaw_splitChannel] at hlaw
  have hkl' : klDiv (((mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm).map
      (receiveUniformLinearMap Φ j B e)) (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := by
    rw [hlaw]
    exact hkl
  have h := mimo_receiver_comparison_core Φ j B e hF code H δ hδ.le (hpsd j) hkl'
  rw [physicalCrossOutputLaw_splitChannel] at h
  have hν : mimoCodeUserLaw code = (fun i => codeInputLaw code i (codeUniformMessageLaw code i)) := rfl
  rw [hν] at h
  simpa only [p,q,H,C,r,P] using h
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``flag_receiver_entropy_comparison).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "flag_receiver_entropy_comparison depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
