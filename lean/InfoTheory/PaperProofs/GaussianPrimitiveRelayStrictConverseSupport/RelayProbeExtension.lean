import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeJoint
import Mathlib.Probability.Independence.Basic

/-! The actual relay channel can be extended by an independent Gaussian probe noise. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- On the product extension of the whole relay channel by a fresh Gaussian, the original
channel variables are independent of that Gaussian. Retaining the message, relay noise, and
fresh Gaussian gives the three-coordinate law used to evaluate the probe. -/
theorem relayProbe_fresh_extension {n M : ℕ} (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := RelayCode.priorLaw n π
    let ν := gam n 1
    let ζ := μ.prod ν
    let E (p : (Fin M × V n × V n) × V n) := (p.1.1, p.1.2.1, p.2)
    (Prod.fst ⟂ᵢ[ζ] Prod.snd) ∧ MeasurePreserving E ζ μ := by
  let ν := gam n 1
  let μ := RelayCode.priorLaw n π
  let A := π.prod ν
  let assoc : (Fin M × V n) × V n ≃ᵐ Fin M × V n × V n := MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving assoc (A.prod ν) μ := measurePreserving_prodAssoc _ _ _
  have hProj : MeasurePreserving (fun p : Fin M × V n × V n => (p.1, p.2.1)) μ A :=
    (measurePreserving_fst (μ := A) (ν := ν)).comp (MeasurePreserving.symm assoc hAssoc)
  refine ⟨?_, hAssoc.comp (hProj.prod (MeasurePreserving.id ν))⟩
  exact indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
