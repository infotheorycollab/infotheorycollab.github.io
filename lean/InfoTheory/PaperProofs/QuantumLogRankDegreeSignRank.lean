import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Recurrence
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.BinaryDegree
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Parseval
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Obstruction
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Chebyshev
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.ListSampling
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Protocol
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.SignRank
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.ObstructionFull
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.ExactRank

/-! Paper proofs for quantum log-rank, one-sided degree, and approximate sign rank. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
