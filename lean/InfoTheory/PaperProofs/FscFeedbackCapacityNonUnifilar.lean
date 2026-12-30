import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Encoder
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.OMin
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Positivity
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.QGap
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Undec

/-!
# Limits for the feedback capacity of non-unifilar finite-state channels

Capacities are the operational ones of `Support.Defs`: average error probability, uniformly over
the initial state, for codes with and without feedback.

* Renewal prediction-test channels: `RData.capFb_eq`, `RData.capNoFb_eq`, `RData.dirInfo_le_wins`.
* The three-state channel: `Wexog_pos`, `Wex_capNoFb`, `Wex_capFb`, `Wex_capFb_enclosure`, `Wex_no_unifilar`.
* Duality gap of finite `Q`-graphs: `qgraph_gap_nodes`, `qgraph_gap_upper` with `card_CNode`.
* Loss of finite-graph predictions: `encoder_loss_lower`, `encoder_loss_upper`.
* The one-parameter family: `capNoFb_exog`, `capFb_exog`, `capCurve_shape`, `capFb_not_definable`,
  and `capFb_not_definable_exp`, which assumes `WilkieTheorem`.
* Undecidability of a strict feedback gain: `undecidable_gain`, `undecidable_threshold`, which
  assume `RoteTheorem`.

`WilkieTheorem` and `RoteTheorem` are published theorems, stated in `Support.CitedInputs`.
-/

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The finite-state channel axiom guard found no theorems."
  logInfo m!"Finite-state channel axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
