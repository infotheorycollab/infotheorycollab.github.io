import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ClassificationTheorems
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.EllipticSumsetBounds
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExactSizeCoupling
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExternalHypotheses
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeCases02
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeClassification
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeCubic
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeSetup
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeSingular
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.NearCosetWindow
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.NextStratumDichotomy
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.PaperStatements
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantAvoidance
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantRestriction
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SharpnessConstruction
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SharpnessDescent
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.TwistedCubicExtension
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Eval
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Rank

/-!
# Rational-Normal-Curve Extensions, Index-Two Coset Criteria, and a Sharp Length Threshold for Non-GRS MDS Codes

Entry module importing all support modules and running the standard-axiom guard over every
exported theorem in `InfoTheory.PaperProofs.NonGrsMdsSchurClassification`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.NonGrsMdsSchurClassification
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
