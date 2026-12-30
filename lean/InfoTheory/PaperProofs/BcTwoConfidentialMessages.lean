import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Tables
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Channels
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Region
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Product
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Info
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Regions
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Operational
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.CitedInputs
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Multiletter
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Capacity
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.CitedInstance
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Fiber
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Attain
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Blackwell
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Planar
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Envelope
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Profile
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Binary
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Boundary
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Statements

/-! # Broadcast channels with two confidential messages

Capacity regions, additivity and outer-bound gaps for the discrete memoryless broadcast channel
with two mutually confidential messages, under weak secrecy. The single assumption is the named
hypothesis `LMSYInnerBound` (Liu, Maric, Spasojevic and Yates 2008, Theorem 4), which says that the
inner bound is contained in the capacity region. The outer bound on the capacity region
(`capacity_subset_outer`), `outer_bounds_coincide`, `product_identity`, `fiber_sum_formula` and
`outer_reversal_sum` are proved without it. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.BcTwoConfidentialMessages
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms {extra}"
      count := count + 1
  if count == 0 then
    throwError "axiom guard checked no declarations"
  logInfo m!"Checked axioms of {count} theorems."
