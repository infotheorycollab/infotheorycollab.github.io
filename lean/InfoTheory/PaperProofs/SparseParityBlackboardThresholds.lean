import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.AdaptiveTrace
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.Decoding
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.CitedInputs
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FourierEnergyExtra
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SimultaneousBounds
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.InteractiveBounds
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.EnvelopeG
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SublinearUpper
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.KrawtchoukSphere
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SublinearAsymp
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.GibbsSplitting
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.LinearRateBounds
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.BatchBounds

/-! Formal proofs for the manuscript
*Blackboard Thresholds for Learning Sparse Parities with Noise*:
Proposition 1, Lemmas 1–3, Theorems 1–5, and Corollaries 1–3. -/

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.SparseParityBlackboardThresholds
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
