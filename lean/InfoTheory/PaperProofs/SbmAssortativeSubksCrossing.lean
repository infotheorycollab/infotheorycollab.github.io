import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Crossing
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridTransfer
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitBinary
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitFace
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PathSlope
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Refined
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeExpansion
import Lean.Util.CollectAxioms

/-! Stochastic block model crossing barriers. Audit the full support tree,
including private lemmas and results not used in the final threshold formula. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut results := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci matches .thmInfo _ | .axiomInfo _ then
          results := results + 1
          let axs ← collectAxioms ci.name
          unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
            throwError "Unexpected axioms for {ci.name}: {axs}"
  unless modules == 58 && results > 0 do
    throwError "Incomplete proof imports ({modules} modules, {results} results)"
  logInfo m!"Checked {results} results in {modules} support modules"
