import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalNetworkIndependentArrivals
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalOrderedTrajectory
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSnapshotSequence
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PerturbedOperationalDomination
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBComplexPGF
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBPhysicalStationary
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelCouplingRegionDuality
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIPersistentSeparation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryOperational
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryStratumDimension
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometrySymmetricDimension
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelayResults
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelayExistence
import Lean.Util.CollectAxioms

/-! Guarded verification entry for slotted ALOHA with multipacket reception. -/

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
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

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
