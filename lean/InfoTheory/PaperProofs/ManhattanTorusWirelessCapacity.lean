import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassPatchPolytope
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityGainSupremum
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityRatio
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityStripeSeam
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIBondService
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.ReversalCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.SymmetricRingGap
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.SymmetricStarGap
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.SymmetricTorusGap
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopPlusCount
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopStripeCount
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopUniformAchievability
import Lean.Util.CollectAxioms

/-! Guarded entry for the Manhattan torus wireless capacity proofs. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf (Lean.privateToUserName name) && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
