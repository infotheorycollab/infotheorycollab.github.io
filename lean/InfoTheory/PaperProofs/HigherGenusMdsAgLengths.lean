import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.DivisorClasses
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.DegreeFormula
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.SchemePlaces
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.LocalGeometry
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Orbits
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Composed
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Twist
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Euler
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Closed
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sections
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Quadratic
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Local
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Realize
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fibers
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Criterion
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Binary
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Families
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Universal
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sampling
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Paths
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Density
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Square
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.GenusThree
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Multiplier
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Consequences
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Branches
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Radius
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Mixture
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Optimize
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Upper
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Spectrum
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fourier
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Decay
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Trace
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fejer
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Deficit
import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Moore

/-! Checked components of the length bounds for higher-genus MDS AG codes. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.HigherGenusMdsAgLengths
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
