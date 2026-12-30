import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianProjectionMoments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveUniformPhysicalLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveCastEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveReservedFlatLaw
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped Classical ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000
/-- Physical receiver projection comparison given finite projected KL. -/
theorem mimo_receiver_comparison_core {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0)
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ)
    (hk : klDiv (((mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm).map
      (receiveUniformLinearMap Φ j B e))
      (vectorGaussian (0 : Fin (n * ∑ t : Fin L, flagOutputWidth p q t.val*2) → ℝ) 1) ≠ ⊤) :
    triangularOutputEntropy (fun t => flagOutputWidth p q t*2)
      (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q)
        (fun j i => mimoChannelLinear H j i) Φ j (δ^2) (mimoCodeUserLaw code)).snd ≤
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (mimoNoisyInterferenceLaw code H j) + (n : ℝ) *
        (((∑ t : Fin L, flagOutputWidth p q t.val*2 : ℕ) : ℝ) * (Real.log (2*Real.pi)/2 + (1/4 : ℝ)/2) -
         (mimoQuadratureCount N : ℝ)*(-Real.log ((Real.sqrt (2*Real.pi*(1/4 : ℝ)))⁻¹))) := by
  let μ := (mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm
  let A := receiveUniformLinearMap (n := n) Φ j B e
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (blockUnflatten n (mimoQuadratureCount N)).symm.measurable.aemeasurable).mpr inferInstance
  have hm := mimoSmoothedCross_flat_moments code H j δ hδ
  have h := gaussian_projection_of_finite_moments μ (1/4) (by norm_num) A
    (receiveUniformLinear_gaussian_quarter Φ j B e hF) hm hk
  have hres := mimoResidual_entropy_lower_finite code H j δ hδ hpsd
  have hreserved := receiveBlock_entropy_flat n (mimoQuadratureCount N) (mimoReservedCrossLaw code H j δ)
  rw [mimoReservedCross_flat_eq_translate] at hreserved
  have hlaw := receiveUniformLinear_physical_law Φ j B e code H δ
  let P := (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q)
      (fun j i => mimoChannelLinear H j i) Φ j (δ^2) (mimoCodeUserLaw code)).snd
  let w := fun t => flagOutputWidth p q t*2
  haveI : IsProbabilityMeasure P := by
    dsimp [P,physicalCrossOutputLaw,Measure.snd]
    apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    apply Measurable.aemeasurable
    unfold realFrame
    fun_prop
  have hflat := receiveLayer_entropy_flat w n L P
  haveI : IsProbabilityMeasure (P.map (layerTimeFlattenEquiv w n L).symm) :=
    (Measure.isProbabilityMeasure_map_iff (layerTimeFlattenEquiv w n L).symm.measurable.aemeasurable).mpr inferInstance
  have hcast := receiveOutputCast_entropy w n L (P.map (layerTimeFlattenEquiv w n L).symm)
  change canonicalDensityEntropy _ P ≤ _
  rw [hflat, ← hcast, ← hlaw]
  rw [hreserved] at hres
  norm_num at h ⊢
  linarith
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimo_receiver_comparison_core).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimo_receiver_comparison_core depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
