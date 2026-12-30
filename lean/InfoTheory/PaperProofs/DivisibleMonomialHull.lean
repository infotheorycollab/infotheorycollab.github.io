module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Families
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.FiniteBounds
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.LinearSets
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Small
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Threshold
meta import Lean.Util.CollectAxioms

/-!
# Monomial hulls of divisible codes

The results use pulled-back scaled hulls on linear subspaces. The finite
certificates are explicit hypotheses (Profile, ceilingTest, FiveTable,
FourTable, BucketTable, Cycle.Table, and the initial data for Frame.chain_family).
Keevash is a separate additive-basis assumption confined to the odd
high-divisibility bound. The characteristic-two branch has no such dependency.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let ns := `InfoTheory.PaperProofs.DivisibleMonomialHull
  let mut count := 0
  for (name, info) in env.constants do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      let axioms ← collectAxioms name
      let extra := axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms {extra}"
  if count == 0 then throwError "No theorems found under {ns}"
