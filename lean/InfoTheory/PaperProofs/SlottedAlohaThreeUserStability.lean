import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentPrintedEquivalence
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentPrintedConsequences
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteZeroAccessRegion
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricSmoothStationaryBarrier
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAllLoadsBarrier
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFastLaw
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceBernoulli
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaDominantStable
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaExactRegion
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaDiscreteContrast
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTimeContrast
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgStationaryService
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgAxisCollision
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgAssociationLift
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgCounterexampleClosure
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaLightTrafficSensitivity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaPrintedMoments
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaMomentAxes
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInteriorStationaryMoments
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AntidiagonalQueueIdentities
import Lean.Util.CollectAxioms

/-! Guarded entry for the three-user Slotted ALOHA stability proofs. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
