import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Scalar
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Slice
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Singleton
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Logistic
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.LogBounds
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.ConstBounds
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Clip
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.ClipOdds
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.LocalCore
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.SliceLocal
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.CondLaw
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Reveal
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Identities
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Energy
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Dense
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Constant
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Draws
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Uniform
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Separation
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Statements

/-! Checked estimates for the sharp modified log-Sobolev constant on the Boolean slice. -/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.BooleanSliceSharpMlsi
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The Boolean slice axiom guard found no public theorems"
