import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.AssignmentLimit
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Diagonal
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.FrameMatrix
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Matching
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Outputs
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Saturation
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.TracePeak
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Uniform

/-!
Semi-deterministic classical–quantum broadcast channels.

The operational statements in CQ use bits. Matrix variational calculations
use natural units and are translated in CQ.gamma_block and CQ.block_lift.
External coding, entropy and trace inequalities are explicit hypotheses.
Finite BB84 orbit enumeration is a separate numerical certificate.
-/

set_option maxHeartbeats 4000000 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if resultNamespace.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked < 350 then
    throwError "The axiom guard found too few theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
