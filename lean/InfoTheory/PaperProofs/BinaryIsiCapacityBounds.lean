import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ChangeBasis
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.RowMass
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Toeplitz
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.LowSnrAlgebra
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PosSemidefinite

/-! Guarded entry for the binary ISI capacity bounds. -/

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
