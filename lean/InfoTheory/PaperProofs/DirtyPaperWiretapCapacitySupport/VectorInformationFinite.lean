import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorPowerCoordinates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveTranslateMoments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianShiftKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- Finite-power real-vector inputs have finite mutual information with the
actual standard Gaussian observation, including at zero SNR. -/
theorem blockGainInformation_ne_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) (t : ℝ) : jointInformation (blockGainJoint μ t) ≠ ⊤ := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Real.sqrt t) • LinearMap.id
  let G := vectorGaussian (0 : Fin n → ℝ) 1
  let T := conditionalTranslate (μ.prod G) L
  have hL : Measurable (⇑L) := L.toContinuousLinearMap.measurable
  have hm : ∀ i, Integrable (fun z => (z.2 i)^2) T :=
    conditionalTranslate_gaussian_moments μ 1 L (fun i => blockPower_coordinate_integrable μ hμ i)
  have hTmeas : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1,z.2+L z.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hL.comp measurable_fst))
  haveI : IsProbabilityMeasure T := by
    dsimp [T, conditionalTranslate]
    exact (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).mpr inferInstance
  have hk : conditionalReferenceKL T G ≠ ⊤ :=
    conditionalTranslate_gaussian_kl_ne_top μ 1 (by norm_num) L hL hm
  have hchain := jointMutualInformation_add_klDiv_output T G
  have hmi : jointMutualInformation T ≠ ⊤ := by
    intro hh
    rw [hh, top_add] at hchain
    exact hk hchain.symm
  have he : T = blockGainJoint μ t := by
    dsimp [T, conditionalTranslate, blockGainJoint, G, vectorGaussian]
    congr 1
    funext z
    simp [L, add_comm]
  rw [← he]
  exact hmi

open Lean in
run_cmd do
  for decl in #[``blockGainInformation_ne_top] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
