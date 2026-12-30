import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableEncodings
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CitedInputs
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.GridCover
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.InteriorShadow
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetail
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CodeHelpers
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.QuasiBinning
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaConverse
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaAchievability
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidExtraction
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAG
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAGExec
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidSandwich
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetailSearch
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetailComplete
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Computability
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkFlow
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkCode
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSink
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.P4Separation

/-!
# Secure Network Coding with General Wiretap Sets: Complete Lean 4 Formalization

Entry module for the manuscript *Secure Network Coding with General Wiretap Sets:
Penalized Entropic Capacity, Computability Classification, and Single-Sink Exactness*.

All analytical results in the manuscript are formally proved with zero `sorry`, zero `admit`,
zero custom axioms, and zero `native_decide`:
- **Theorem 1 (`thm:penalized`)**: `theorem1_penalized_formula`
- **Theorem 2 (`thm:matroid`)**: `theorem2_matroid_sandwich`
- **Lemma 1 (`lem:interior-shadow`)**: `lemma1_interior_ball`, `lemma1_shadow_property`
- **Theorem 3 (`thm:computability`)**: `theorem3_computability_equivalence`
- **Corollary 1 (`cor:undecidable`)**: `corollary1_conditional_undecidable`
- **Theorem 4 (`thm:single-sink`)**: `theorem4_single_sink_capacity`
- **Proposition 1 (`prop:p4`)**: `proposition1_p4_separation`
- **Lemma 2 (`lem:quasi-bin`)**: `lemma2_quasi_uniform`, `lemma2_random_binning`
- **Lemma 3 (`lem:grid-cover`)**: `lemma3_grid_cover`
- **Non-vacuity witnesses for `CitedInputs`**: `matusFreeExpansion_witness_m1`, `yashfeRank3_nonvacuous_witness`
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.SecureNetworkCodingWiretap
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required : Array Name := #[
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.theorem1_penalized_formula,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.theorem2_matroid_sandwich,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.lemma1_interior_ball,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.lemma1_shadow_property,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.theorem3_computability_equivalence,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.corollary1_conditional_undecidable,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.theorem4_single_sink_capacity,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.proposition1_p4_separation,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.lemma2_quasi_uniform,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.lemma2_random_binning,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.lemma3_grid_cover,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.CitedInputs.matusFreeExpansion_witness_m1,
    ``InfoTheory.PaperProofs.SecureNetworkCodingWiretap.CitedInputs.yashfeRank3_nonvacuous_witness
  ]
  for name in required do
    unless env.contains name do
      throwError "Required theorem {name} not found in environment"
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on disallowed axiom {dependency}"
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
