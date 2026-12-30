import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianScaling

/-! Invertible receiver normalization preserves the unnormalized Eve leakage. -/

open MeasureTheory InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.GaussianDhtAffineBridge
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {n : ℕ} {P Q A B : ℝ} (code : GaussianWiretapBlockCode n P Q A B)

/-- Joint law of both unit-noise receiver observations of the operational code. -/
noncomputable def normalizedObservationLaw : Measure (Fin (code.extraMessages+1) ×
    (Fin n → ℝ) × (Fin n → ℝ)) :=
  code.law.toMeasure.map (fun z =>
    let T := code.signal z + code.state z
    (code.msg z,(Real.sqrt A)⁻¹ • (T+code.noiseY z),(Real.sqrt B)⁻¹ • (T+code.noiseZ z)))

theorem normalizedObservation_measurable :
    Measurable (fun z : code.Sample =>
      let T := code.signal z + code.state z
      (code.msg z,(Real.sqrt A)⁻¹ • (T+code.noiseY z),(Real.sqrt B)⁻¹ • (T+code.noiseZ z))) := by
  have hs : Measurable code.signal := code.encode_measurable.comp
    (code.msg_measurable.prodMk (code.state_measurable.prodMk code.seed_measurable))
  have h := hs.add code.state_measurable
  exact code.msg_measurable.prodMk
    (((h.add code.noiseY_measurable).const_smul (Real.sqrt A)⁻¹).prodMk
      ((h.add code.noiseZ_measurable).const_smul (Real.sqrt B)⁻¹))

/-- The normalized Eve view of a physical code has its original uniform
message marginal and precisely its original mutual information. -/
theorem normalizedEve_information (hB : 0 < B) :
    let Eve := (normalizedObservationLaw code).map (fun p => (p.1,p.2.2))
    IsProbabilityMeasure Eve ∧ Eve.fst = toMeasure ProbDist.uniform ∧
      jointInformation Eve = blockMutualInformation code.eveLaw := by
  intro Eve
  let E := (MeasurableEquiv.refl (Fin (code.extraMessages+1))).prodCongr
    (blockRescale (n := n) (Real.sqrt B) (Real.sqrt_ne_zero'.mpr hB))
  have hE : Eve = code.eveLaw.map E := by
    have hs : Measurable code.signal := code.encode_measurable.comp
      (code.msg_measurable.prodMk (code.state_measurable.prodMk code.seed_measurable))
    have he : Measurable (fun z => (code.msg z, code.signal z + code.state z + code.noiseZ z)) :=
      code.msg_measurable.prodMk ((hs.add code.state_measurable).add code.noiseZ_measurable)
    dsimp only [Eve, normalizedObservationLaw, GaussianWiretapBlockCode.eveLaw]
    rw [Measure.map_map (by fun_prop : Measurable (fun p : Fin (code.extraMessages+1) ×
      (Fin n → ℝ) × (Fin n → ℝ) => (p.1,p.2.2))) (normalizedObservation_measurable code),
      Measure.map_map E.measurable he]
    congr 1
    funext z
    let y := code.signal z + code.state z + code.noiseZ z
    change (code.msg z,(Real.sqrt B)⁻¹ • y) =
      (code.msg z,fun i => y i / Real.sqrt B)
    apply Prod.ext
    · rfl
    · funext i
      change (Real.sqrt B)⁻¹ * y i = y i / Real.sqrt B
      rw [div_eq_mul_inv, mul_comm]
  refine ⟨?_,?_,?_⟩
  · rw [hE]
    exact (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  · have hView : Measurable (fun p : Fin (code.extraMessages+1) ×
        (Fin n → ℝ) × (Fin n → ℝ) => (p.1,p.2.2)) := by fun_prop
    dsimp only [Eve, normalizedObservationLaw, Measure.fst]
    rw [Measure.map_map hView (normalizedObservation_measurable code),
      Measure.map_map measurable_fst (hView.comp (normalizedObservation_measurable code))]
    exact code.msg_uniform
  · rw [hE]
    exact jointInformation_map_snd_equiv code.eveLaw (blockRescale _ (Real.sqrt_ne_zero'.mpr hB))

open Lean in
run_cmd do
  for decl in #[``normalizedObservationLaw, ``normalizedObservation_measurable,
      ``normalizedEve_information] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
