import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ErlangKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.StationaryReduction
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.AllSnrIsing
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzTools
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzLimit
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ExplicitHMMs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ImmseHmm
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.LowSnrCapacity
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.MarkovCollapse
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.HmmAndTwoTap
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.HighSnrLocal
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.HighSnrMain
import Lean
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ChangeBasis
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.RowMass
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Toeplitz
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.LowSnrAlgebra
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PosSemidefinite

/-!
# Asymptotic Capacity, Markov-Order Suboptimality, and Hidden-Markov Separation
# for Binary-Input Gaussian ISI Channels

Guarded entry for the binary-input Gaussian ISI preprint. This checkpoint includes
the all-SNR scalar maximum and strict quartic estimate in Proposition 1, finite-block
continuity, the Padé matrix bound, and intermediate results for the low- and high-SNR
proofs. The channel reductions in `CitedInputs` are hypotheses. Their current
formulations include paper-specific steps beyond the cited external results.
-/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.BinaryIsiCapacityBounds
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
