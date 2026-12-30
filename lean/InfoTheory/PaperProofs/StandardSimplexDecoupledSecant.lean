import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.Secant
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.StepKernel
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.StepKernelContinuous
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.ProjectedGershgorin
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.ProjectedGershgorinConcrete
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.RadialConvexity
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.AnalyticRange
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.AsymptoticTail
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.RadialReduction
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.IntegrabilityAndTail
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.GeometricPolar
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.GeometricReduction

/-! # Quadratic aligned-arc bounds on the normalized three-cell simplex -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
