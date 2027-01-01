import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRegularityExact
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceCoreExact
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDeficitArea
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExpansionExact
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCliffCoupling
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedVariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionPrintedBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionExclusion
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormConsequences

/-!
# Gaussian source broadcast with bandwidth mismatch

This entry collects the concrete Gaussian-code proofs of the manuscript's
numbered analytical results. The two explicitly numerical propositions
are certified separately by the outward-rounded arithmetic script.

The operational region is `AchievableRegionK` and its two-receiver
specialization `AchievableRegion2`. Receiver noise marginals are independent
of the source and channel input, and may be recoupled across receivers.
The posterior trace proofs use projections measurable in the conditioning
observations, including on the fresh-noise degradation space.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required : Array Name := #[
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma1_clipping_reduction_same_sample,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma1_actual_dualSnr_regularities,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrWeightedCovariance_integral_eq_and_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_b_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem2_finite_code_actual_cutoff,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem2_universal_outer_bound_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem3_part_a_exact_K_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem3_part_a_exact_pair_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem3_part_b_cliff_real,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.rfzH_at_d1_tendsto,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_a,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_b,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_c_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xPlus_homog,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xMinus_homog,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xPlus_strictMono_M,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xPlus_strictAnti_d,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xMinus_strictAnti_M,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.xMinus_strictMono_d,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.b_mul_xPlus_strictConcaveOn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_b_mul_xPlus,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrSourceCovariance_projectedVariance_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongPosterior_projectedVariance_ge,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_a_finite_code_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_a_printed,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lambdaPsi0_supergradient,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_exact_slice_ode,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_b_slice_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_b_open_neighborhood_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_c_first_branch,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_c_b_eq_one,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_closed_form_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_rational_witness_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_high_snr_penalty_actual
  ]
  for req in required do
    unless env.contains req do
      throwError "Required main declaration missing: {req}"
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if resultNamespace.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems ({required.size} required main declarations verified)."
