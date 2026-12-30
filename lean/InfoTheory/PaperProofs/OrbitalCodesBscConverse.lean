import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.DisjointUnions
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OrbitCounting
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PairBound
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OverlapUnions
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Supports
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Charges
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.StepCosts
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Wreath
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathCount
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathMoves
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathDichotomy
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.BallPacking
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Iso5
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Prop1
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.ChiefSeries
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Support
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.HalvingStep
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OrbitBridge
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm2
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureLocal
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureIndex
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureSplit
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureWreath
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Removal
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm1
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Refutation

/-! Finite comparisons for binary orbital codes. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.OrbitalCodesBscConverse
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
