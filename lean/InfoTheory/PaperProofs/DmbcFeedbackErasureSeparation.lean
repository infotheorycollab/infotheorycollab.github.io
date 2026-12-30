import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardRelabel
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessGap
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Causality
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeParity
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CutGap
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectWitness
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Operational
import Lean.Util.CollectAxioms

/-! Generalized Dueck broadcast channels. Audit the full support tree,
including private lemmas and results not used in the final capacity formula. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut results := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci matches .thmInfo _ | .axiomInfo _ then
          results := results + 1
          let axs ← collectAxioms ci.name
          unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
            throwError "Unexpected axioms for {ci.name}: {axs}"
  unless modules == 69 && results > 0 do
    throwError "Incomplete proof imports ({modules} modules, {results} results)"
  logInfo m!"Checked {results} results in {modules} support modules"
