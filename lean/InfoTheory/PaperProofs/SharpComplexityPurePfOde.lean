import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.GaussianSchedule
import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.ExponentialUnrolling
import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.ShiftConcentration
import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.GaussianVectorAlgebra
import Lean

/-!
Partial formalization of probability-flow ODE solver bounds. The entry collects the
Gaussian cancellation identities, first-order stationary Gaussian contraction, and
exponential Runge–Kutta coefficient estimates.
-/

open Lean in
run_cmd do
  let ns := `InfoTheory.PaperProofs.SharpComplexityPurePfOde
  let env ← getEnv
  for decl in [`gaussianVectorDistinctTimeGadget,
      `gaussianVectorScoreDifference, `rk_affine_vector, `rk_affine, `advance, `distinct_times, `pair_cancel, `gaussianOU_law,
      `gaussianScore_eq_deriv_log, `gaussianDistinctTimeGadget, `gaussianMismatchedScore,
      `stationary_output_law, `stationaryGridCount_of_gaussianScaleBound,
      `linearStage_driftPerturbation, `stepScale_telescope, `propagatedDriftCoeff_abs_le] do
    unless env.contains (ns ++ decl) do
      throwError "missing theorem {decl}"
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
