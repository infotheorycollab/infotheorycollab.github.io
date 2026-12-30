import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevLine
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingContraction
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoBijection
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgatedGain
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.HighRateBoundary
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEndpoint
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PlotkinThree
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorEndpoint
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.QuarterThreshold
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiContinuity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SpectralEndpoint
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StrictStraight
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WeakExpansion

/-! # Noisy BSC feedback reliability

The scalar model remains available through its original import. This entry collects
the converse and coding arguments and audits every public theorem in the package.
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on nonstandard axiom {dependency}"
  unless count > 0 do
    throwError "The noisy feedback axiom guard found no public theorems"
  logInfo m!"Noisy feedback axiom guard checked {count} theorems"
