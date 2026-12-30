import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.Duality
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.LikelihoodSplit
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepair
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ProtocolAndEnvelopes
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.CitedInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ContinuityModulus
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepairRate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.MollifierStability
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.MollifierStabilityExact
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ConvergenceRates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RoundComplexityZeroFace
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLemma
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPAndComputability
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateOneLetter

/-! Paper proofs for two-way lossy computability and round complexity. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required : Array Name := #[
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.proposition1_exact_convex_duality,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.eq9_envelope_representation,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.lemma1_dimension_free_continuity_modulus,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.proposition2_three_round_exact_zero_repair,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem1_l1_defect_stability_left,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem1_l1_defect_stability_right,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem1_l1_defect_stability_left_exact,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem1_l1_defect_stability_right_exact,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem2_ma_ishwar_convergence_rate,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem3_operational_convergence_rates,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.corollary1_round_complexity_bound,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.corollary1_round_complexity_bound_sharp,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.explicitRoundBoundInteriorSharp_size,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.explicitRoundBoundZeroFace_size,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.lemma2_tensor_bernstein_error,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem4_explicit_bernstein_lp,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.theorem5_computability_and_polytime,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram.theorem4_original_input_bernstein_lp,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram.decodeOriginalOutput,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram.originalMachine_finiteAlphabet,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.theorem5_uniform_estimator,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.theorem5_positive_target_time,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.theorem5_zero_face_time,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.theorem5_one_letter_time,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.decodeEstimatorOutput,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.estimatorMachine_finiteAlphabet,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein.withinTolerance_operational,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.kaspiFixedRoundInput_nonempty,
    ``InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.khachiyanLPInput_nonempty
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
