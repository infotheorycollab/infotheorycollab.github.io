import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.AdditivePredictionEnergy
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockEnergyCoordinates
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockPowerBudget
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CenteredCode
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalAuxiliary
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalCorrelation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalProduct
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseInformationAlgebra
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianDistortionInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnr
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnrOperational
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridPosterior
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridSchemeProperties
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MacPredictionTower
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MaximalCorrelationProjection
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ModeMarginals
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ModePredictionLoss
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalBounds
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalConverse
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PosteriorRegressionAlgebra
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PredictionContraction
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PrivateGrouping
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.RandomizedCode
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarGaussianReadouts
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SeededModes
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SourceCommonMode
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.UncodedAchievability

/-! The operational converse and both exact distortion regimes for the bivariate Gaussian MAC. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if resultNamespace.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
