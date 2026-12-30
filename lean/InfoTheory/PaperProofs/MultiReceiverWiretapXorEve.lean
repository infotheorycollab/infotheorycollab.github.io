import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapLimitsAssembly
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Decision
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapUpper
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapLimits
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapZero
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Joint
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Results
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Continuity
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ParallelMixture
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Shearer

/-! Collect the finite-alphabet wiretap results. The regularized capacity formula,
single-receiver coding theorem, Csiszár–Körner characterization, the Löwner
criterion, and real quantifier elimination are external literature inputs. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms {extra}"
      count := count + 1
  if count == 0 then
    throwError "wiretap theorem guard checked no declarations"
  logInfo m!"Checked axioms of {count} wiretap declarations."
