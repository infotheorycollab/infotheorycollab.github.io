import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Composition
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Stability
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.WinnerSlots
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CellSplitting
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.TranscriptCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AdaptiveCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AmbientPoissonSplit
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CommonSeedAveraging
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.StatePotential
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ConditionalDriftTelescoping
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MeasurablePacketPolicy
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PotentialAccounting
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ReachableTestRegions
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPosterior
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ChronologicalPacketField
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveMeasurability
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLawSubregion
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotPotential
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ChronologicalPoissonCapacity
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialCertificateBounds
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialCertificateCapacity
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialReportFeedback
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowExtensions

/-! Formal proofs for the count-two collision-channel genie. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
