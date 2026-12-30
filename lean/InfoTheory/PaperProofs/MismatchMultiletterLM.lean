import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Instances
import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Reach

/-! The mismatch capacity and the multi-letter LM rate.

| Result | Declaration |
|---|---|
| Theorem 1 | `capacity_eq_of_driftCertificate` |
| Theorem 2 | `finiteLengthConverse` |
| Proposition 2 | `dominationConverse`, `capacity_eq_of_domination` |
| Proposition 3 | `commonSupport_certificate`, `fullSupport_certificate`, `binaryCertificate_domination_iff` |
| Corollaries 1 and 2 | `capacity_eq_of_fullSupport`, `capacity_eq_of_binaryInput` |
| Corollary 3 | `exponential_decay_below_capacity`, `thresholdCapacity_eq`, `constantMarginCapacity_eq` |
| Corollary 4 | `strict_multiletter_gain` |
| Lemmas 1 to 4 | `contiguity`, `secondMomentAdvantage`, `driftBounds`, `kLetterLM_ge_of_block`, `kLetterLM_tendsto` |
| Proposition 4 | `noDriftObstruction` |
| Proposition 5 | `blockCertificate_iff`, `blockDomination_iff`, `generalizedCertificate_collapse` |
| Example 1 | `sparseExample_obstructions`, `sparseExample_all_blocks` |

Published theorems enter only as the named hypotheses of `CitedInputs` and the two numerical
bounds `GainSingleLetterBound` and `GainAchievableRate`. -/

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ownNamespace : Name := `InfoTheory.PaperProofs.MismatchMultiletterLM
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if ownNamespace.isPrefixOf (Lean.privateToUserName name) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no declarations."
  logInfo m!"Axiom guard passed for {checked} declarations."

end InfoTheory.PaperProofs.MismatchMultiletterLM
