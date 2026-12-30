import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.FiniteEntropyChain
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.MainTheorems
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryPinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordPinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayConditionalDivergence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPartition
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeIMMSE
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePositive
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInputEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeReference
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeEntropyBalance
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianLinearCombination
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationIndependence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportStep
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportAggregate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationChainRule
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationPower
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationUpdate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryZero
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInnovationInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRatePinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.TrialGaussian
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosteriorMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformationIncrement
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDensity
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInnovationKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeZeroRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateZero
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationHistoryUpdate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryRiskPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCoupledMean
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySignalStep
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateInnovationKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryTransportPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryCoupledDraws
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCoupledDrawsProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeFinalTransportAggregate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeAffineRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticDensity
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryCovariance
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeActualPosterior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianMeanDivergence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeFiniteTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportOperational
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticConditional
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedReference
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeGaussianEquality
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeActualCodewords
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticTower
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservationMean
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProfile
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticUnbiased
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayConditionalAwgnMixture
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedActualLaw
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedError
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedPhysicalSplit
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRateCodeword
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedChannel
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPerSnrTest
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayBenchmarkRPC
import Lean.Util.CollectAxioms

/-!
# The Strengthened Cutset Bound Is Not Tight for the Gaussian Primitive Relay Channel

Top-level Lean 4 entry module for the analytical proofs of the Gaussian primitive relay
strict-converse paper (`paper/gaussian-primitive-relay-strict-converse/main.tex`).

## Organization

* `Support/Params.lean`: Channel parameters `RelayParams` (`0 < S12 < Λ`), constants
  (`CEGN`, `a`, `b`, `U0`, `ρ`, `α`, `V0`, `d_min`, `k_max`, `β`, `Φ`, `Δ*`, `g`),
  **Lemma 9 (`RelayParams.lemma_9`)**, and **Remark 1 (`RelayParams.sSup_Phi_eq_deltaStar`)**.
* `Support/Model.lean`: Operational Gaussian primitive relay channel, codes, per-codeword power
  constraint, Fano's inequality (`fano_inequality`, `RelayCode.fano_bound`), `Achievable`,
  `Capacity`, and `capacity_le_of_rateMI_le`.
* `Support/FiniteEntropyChain.lean`: Conditional entropy chain rule for two finite labels.
* `Support/CitedInputs.lean`: Explicit hypothesis propositions for the cited external published
  theorems (`GaussianT2`, `ConditionalGaussianT2`, `VectorIMMSE`) together with non-vacuity
  witnesses (`gaussianT2_self`, `conditionalGaussianT2_self`, `vectorIMMSE_zero`).
* `Support/CouplingAndDeficit.lean`: **Lemma 1** (`lemma_1_unconditional`, `lemma_1_conditional`)
  and **Lemma 2** (`lemma_2`).
* `Support/Pinning.lean`: **Lemma 3** (`lemma_3_core`, `diffEntropy_le_gaussian_vec`,
  `awgn_mi_le_capacity`).
* `Support/RelayPartition.lean`: The conditional relay law, entropy identity, and Gaussian
  coupling of **Lemma 3**, and the Gaussian probe MMSE bound in **Lemma 5(i)**.
* `Support/RelayInformation.lean`: The relay-index posterior and entropy given the destination
  and the message in **Lemma 3**.
* `Support/RelayRatePinning.lean`: The operational rate bound, the lower entropy-power bound
  `d_min ≤ d`, and the conditional relay information upper bound in **Lemma 3**.
* `Support/RelayAuxiliaryGaussian.lean`: The joint law of the auxiliary Gaussian destination
  and the relay state in **Lemma 3**.
* `Support/RelayAuxiliaryInformation.lean`: Operational rate preservation and data
  processing for the auxiliary destination in **Lemma 3**.
* `Support/RelayAuxiliaryMoments.lean`: The auxiliary destination residual second-moment
  bound in **Lemma 3**.
* `Support/RelayConditionalDivergence.lean`: The finite-label conditional information
  bound by divergence to an independent output reference.
* `Support/RelayGaussianInformation.lean`: Conditional information bound in terms of
  output power after adding a fresh Gaussian, including an AWGN information bound
  for arbitrary input priors.
* `Support/RelayPriorLaw.lean`: Relay posterior and Gaussian noise laws for
  arbitrary finite input priors.
* `Support/RelayPriorInformation.lean` and `Support/RelayPriorTransport.lean`: Rate,
  entropy, and Gaussian transport bounds for arbitrary finite priors.
* `Support/RelayPriorAuxiliary.lean`, `Support/RelayCodewordState.lean`, and
  `Support/RelayCodewordPinning.lean`: Pinning for a finite input law with the relay
  state indexed by the actual codeword and relay index.
* `Support/RelayEstimatorProjection.lean` and `Support/RelayProbeProjection.lean`:
  Identification of relay probe MMSE with the conditional-mean error in **Lemma 5(i)**.
* `Support/RelayProbeConditionalRisk.lean`: The operational probe risk is the average
  of the conditional AWGN estimation risks under any finite input prior.
* `Support/RelayProbeIMMSE.lean`: Conditional I-MMSE and the operational bounds in **Lemma 5(i)**.
* `Support/RelayProbeExtension.lean` and `Support/RelayProbeInformation.lean`:
  Fresh noise on the relay-channel extension and finiteness of its conditional information.
* `Support/RelayProbePositive.lean`: Attainment and strict positivity of the probe risk.
* `Support/RelayProbeInputEntropy.lean` and `Support/RelayProbeReference.lean`:
  Finite conditional log density, probe entropy loss, and Gaussian cross-entropy.
* `Support/RelayProbeEntropyBalance.lean` and `Support/RelayProbeConditionalKL.lean`:
  Normalized probe entropy and the conditional divergence integral identity.
* `Support/RelayProbeKappa.lean` and its support:
  Bayes disintegration, operational posterior Gaussian divergence, and **Lemma 5(ii)**.
* `Support/RelayProbeHistorySufficiency.lean`, `Support/RelayProbeHistoryExtension.lean`, and their support:
  Gaussian probe history, its posterior and conditional mean at the sufficient statistic,
  squared-error preservation, and the one-step fresh-noise extension for **Lemma 4**.
* `Support/RelayProbeHistoryState.lean` and `Support/RelayProbeInnovation.lean`:
  The history law and posterior at the actual finite-prior relay state,
  and the conditional law of a centered fresh probe.
* `Support/RelayProbeHistoryEntropy.lean` and `Support/RelayProbeHistoryInformation.lean`:
  Integrable posterior log densities and preservation of conditional cell entropy
  and mutual information under the history statistic.
* `Support/RelayProbeHistoryStateEntropy.lean`: The finite-prior relay entropy
  of the full history and the final entropy-power coupling.
* `Support/RelayProbeHistoryStateStatistics.lean`: The actual relay-prior history's
  sufficient statistic, posterior conditional means, risk, and mutual information.
* `Support/RelayGaussianLinearCombination.lean`: The exact standard Gaussian law
  of a unit-weighted linear combination of a finite independent Gaussian family.
* `Support/RelayProbeInnovationIndependence.lean`, `Support/RelayProbeTransportStep.lean`,
  and `Support/RelayProbeTransportAggregate.lean`: Conditional independence of the
  innovation coupling, projection and correlation bounds, and their finite aggregation.
* `Support/RelayProbeInnovationDivergence.lean` and `Support/RelayProbeInnovationChainRule.lean`:
  The integrated innovation divergence and the KL increment from a fresh probe.
* `Support/RelayProbeInnovationTransport.lean`: The normalized cost of coupling
  a centered innovation with a standard Gaussian.
* `Support/RelayProbeInnovationPower.lean` and `Support/RelayProbeInnovationUpdate.lean`:
  The joint fresh-probe divergence and appending a new coupled Gaussian to earlier draws.
* `Support/RelayProbeHistoryRisk.lean` and `Support/RelayProbeHistoryMeanPrior.lean`:
  The actual finite-history error equals the printed conditional-mean risk.
* `Support/RelayProbeHistoryZero.lean`: The empty history starts at the unobserved
  input's posterior with zero information.
* `Support/RelayProbeInnovationMoments.lean` and `Support/RelayProbeHistoryInnovationInformation.lean`:
  The centered innovation covariance and the exact history information increment.
* `Support/RelayProbePosteriorMoments.lean` and `Support/RelayProbeInformationIncrement.lean`:
  Posterior moment integrability and the lower bound on a finite probe information increment.
* `Support/RelayProbeInnovationDensity.lean` and `Support/RelayProbeHistoryInnovationKL.lean`:
  The measurable conditional innovation divergence and exact risk-minus-information identity.
* `Support/RelayProbeZeroRisk.lean` and `Support/RelayProbeHistoryStateZero.lean`:
  The unobserved input's risk and the actual relay-state posterior at zero probe length.
* `Support/RelayProbeHistoryStateExtension.lean` and `Support/RelayProbeInnovationHistoryUpdate.lean`:
  Updating the actual history with a fresh observation and appending an independent Gaussian draw.
* `Support/RelayProbeHistoryRiskPrior.lean`, `Support/RelayProbeHistoryMeanMoments.lean`,
  and `Support/RelayProbeConditionalProjectionData.lean`: The operational residual risk at every
  history length, posterior mean coordinates, and consecutive-history projection identities.
* `Support/RelayProbeCoupledMean.lean` and `Support/RelayProbeHistorySignalStep.lean`:
  The conditional draw's covariance with the posterior mean and the physical innovation's
  covariance with the preceding estimation error.
* `Support/RelayProbeHistoryTransportPrior.lean` and its support: The operational average
  innovation divergence and transport cost, the complete family of independent Gaussian
  draws, and aggregation with the final history-conditioned draw.
* `Support/RelayCodewordCompression.lean` and `Support/RelayProbeCodewordCompression.lean`:
  The pushforward to distinct codewords preserves the original experiment, normalized
  rate, correlation set, conditional-mean risk, probe information, and entropy power.
* `Support/RelayProbeAffineRisk.lean`: The finite-risk affine MMSE upper bound at fixed
  centered input power.
* `Support/RelaySyntheticObservation.lean` and `Support/RelaySyntheticDensity.lean`:
  The extension by an independent Gaussian, the exact physical observation densities,
  and their codeword and relay factorization.
* `Support/RelayProbeHistoryCovariance.lean`: Each actual centered innovation
  coupling contributes the normalized correlation at its right-endpoint probe risk.
* `Support/RelayProbeActualPosterior.lean`: The original scalar-probe posterior and
  conditional mean use the true finite codeword state, including repeated codewords.
* `Support/RelayGaussianMeanDivergence.lean`: The Gaussian reference KL controls the
  squared discrepancy between means by the linear exponential-tilt bound.
* `Support/RelayProbeFiniteTransport.lean` and `Support/RelayProbeTransportOperational.lean`:
  The finite transport sum, its Riemann limit, both transport bounds, and the
  squared-information and strict sublevel bounds on distinct codeword priors.
* `Support/RelaySyntheticConditional.lean`: The normalized conditional product
  laws give independence of the relay observation and transmitted codeword
  given the physical synthetic observation and relay index.
* `Support/RelayEmulatedReference.lean`: The exact emulated Gaussian posterior
  and the KL split into marginal and conditional divergences.
* `Support/RelayAuxiliaryPinning.lean`: The auxiliary correlation upper bound and
  the full pinning inequalities for operational codes with uniform message labels.
* `Support/TransportIMMSE.lean`: **Lemma 4** (`lemma_4_step_algebra`, `unit_vector_combination`,
  `riemann_right_sum_antitone_sq`, `lemma_4_first`, `lemma_4_deficit`, `lemma_4_gaussian_equality`)
  and **Lemma 5** (`lemma_5_part1`, `lemma_5_part2`, `lemma_5_part3`).
* `Support/SyntheticAndTrial.lean`: **Lemma 6** (`lemma_6_factorization`, `lemma_6_unbiased`,
  `lemma_6_info_cost`), **Lemma 7** (`lemma_7_gaussian_posterior`, `lemma_7_emul_error`), and
  the support-restricted trial decoder inequality (`lemma_8_trial_decoder_on_support`).
* `Support/TrialGaussian.lean`: **Lemma 8** for an actual Gaussian observation
  (`lemma_8_trial_decoder_gaussian`).
* `Support/MainTheorems.lean`: **Proposition 1** (`proposition_1`), **Theorem 1**
  (`theorem_1_strict_gap`, `theorem_1_capacity`), and the **Theorem 2** certificate and
  capacity reductions (`theorem_2_bin_reduction`, `theorem_2_capacity`).
* `Support/RelayPerSnrTest.lean`: **Proposition 1** for the physical channel
  (`RelayCode.relayPerSnrTest_actualCodewords`), the operational code-to-profile bridge,
  the capacity statements in **Theorems 1–2**, and the benchmark interval in **Corollary 1**.
* `Support/RelayAveragePower.lean` and `Support/RelayBenchmarkRPC.lean`: The cited
  average-power coding theorem and its binary Gaussian rate, expurgation under strict
  power slack, and the operational lower endpoint of **Corollary 1**.

Independent outward-rounded interval arithmetic certifies the calculations for Theorem 2's
table and Proposition 2's benchmark rate. The operational capacity upper bound follows
from the relay model, conditional Gaussian transport, and vector I-MMSE.
-/

open Lean InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse in
run_cmd
  for result in [
      -- Lemma 9 & Remark 1
      ``RelayParams.lemma_9,
      ``RelayParams.sSup_Phi_eq_deltaStar,
      ``RelayParams.exists_w0_Phi_pos,
      ``RelayParams.CEGN_eq_b_div_log_two,
      ``RelayParams.tendsto_beta_zero,
      ``RelayParams.tendsto_delta_zero,
      -- Operational model & Fano
      ``fano_inequality,
      ``RelayCode.fano_bound,
      ``achievable_zero,
      ``capacity_le_of_rateMI_le,
      -- Non-vacuity of cited external hypotheses
      ``gaussianT2_self,
      ``conditionalGaussianT2_self,
      ``vectorIMMSE_zero,
      ``gaussianT2_of_conditional,
      -- Lemma 1 & Lemma 2
      ``lemma_1_unconditional,
      ``lemma_1_conditional,
      ``awgnMMSE_le_linear,
      ``lemma_2,
      -- Lemma 3
      ``diffEntropy_le_gaussian_vec,
      ``awgn_mi_le_capacity,
      ``lemma_3_core,
      ``condEnt_eq_log_of_isPost,
      ``condEnt_finite_pair,
      ``condEnt_equiv_finite,
      ``cmi_finite_symmetric,
      ``RelayCode.isPost_relayIndexMass_given_destination,
      ``RelayCode.condEnt_relayIndex_given_destination,
      ``RelayCode.relayState_destinationNoise_jointLaw,
      ``gam_linear_combination_standard,
      ``RelayCode.relayAuxiliaryNoise_stateLaw,
      ``RelayCode.relayAuxiliaryDestination_jointLaw,
      ``mi_pullback,
      ``RelayCode.rateMI_le_auxiliary_observations,
      ``gaussian_residual_second_moment,
      ``RelayCode.relayAuxiliaryResidual_second_moment,
      ``cmi_le_klDiv_independent_reference,
      ``cmi_le_log_gaussian_output_power,
      ``mi_le_awgn_of_uniform_power,
      ``RelayCode.relaySlice_jointLaw_prior,
      ``RelayCode.isPost_relayIndexMass_prior,
      ``RelayCode.isPost_relayIndexMass_given_destination_prior,
      ``RelayCode.condEnt_relayIndex_given_destination_prior,
      ``RelayCode.relayState_destinationNoise_jointLaw_prior,
      ``RelayCode.relayAuxiliaryConditionalInformation_le,
      ``RelayCode.rateMI_le_auxiliary_conditional,
      ``RelayCode.rateMI_le_auxiliary_power,
      ``RelayCode.relayGaussianCorrelationSq_le_kMax,
      ``RelayCode.pinning_on_code,
      ``mi_swap_observations,
      ``RelayCode.mi_finite_symmetric,
      ``RelayCode.measurable_relaySliceDensity,
      ``coupling_stateNoise_jointLaw,
      ``relayGaussianBlend_stateLaw,
      ``RelayCode.relayAuxiliaryDestination_jointLaw_of_noiseLaw,
      ``RelayCode.rateMI_le_auxiliary_observations_of_jointLaws,
      ``RelayCode.relayAuxiliaryResidual_moments_prior,
      ``RelayCode.relayAuxiliaryConditionalInformation_le_of_stateLaw,
      ``RelayCode.rateMI_le_auxiliary_conditional_of_jointLaws,
      ``RelayCode.auxiliaryResidualPower_pos,
      ``RelayCode.prior_relay_mi_le_awgn,
      ``RelayCode.prior_destination_mi_le_awgn,
      ``RelayCode.prior_rateMI_le_relay_entropy,
      ``RelayCode.prior_relay_entropyPower_ge_dMin,
      ``RelayCode.prior_destination_cmi_le_awgn,
      ``RelayCode.relaySliceLog_integrable_prior,
      ``RelayCode.relaySliceEntropy_eq_prior,
      ``RelayCode.relaySlice_gaussian_coupling_prior,
      ``RelayCode.exists_relayPriorCorrelation,
      ``RelayCode.relayPriorCorrelations_le_one,
      ``RelayCode.prior_rateMI_le_auxiliary_power,
      ``RelayCode.prior_auxiliary_bound_at_sup,
      ``RelayCode.pinning_on_prior,
      ``compProd_map_measurableEquiv,
      ``stateGaussianCorrelations_relabel,
      ``stateGaussianJointCorrelations_eq,
      ``condEnt_relabel_observation,
      ``RelayCode.relaySlice_jointLaw_codewords,
      ``RelayCode.finiteInputLaw_admits_codeword_prior,
      ``RelayCode.pinning_on_codewords,
      ``RelayCode.destination_mi_le_awgn,
      ``RelayCode.relay_mi_le_awgn,
      ``RelayCode.rateMI_le_relay_entropy,
      ``RelayCode.relay_entropyPower_ge_dMin,
      ``RelayCode.destination_cmi_le_awgn,
      ``RelayCode.relay_cmi_le_U0_add,
      ``RelayCode.destination_cmi_ge_of_relay_entropy,
      ``RelayCode.destination_cmi_ge_of_correlation_bound,
      ``RelayCode.isPost_relayIndexMass,
      ``RelayCode.relaySliceDensity_normalized,
      ``RelayCode.relaySlice_lintegral,
      ``RelayCode.relaySlice_disint,
      ``RelayCode.relaySlice_jointLaw,
      ``RelayCode.relaySliceLog_integrable,
      ``RelayCode.relaySliceEntropy_eq,
      ``RelayCode.relaySliceEntropy_normalized,
      ``RelayCode.relaySlice_gaussian_coupling,
      ``RelayCode.relayCoupling_stateNoiseLaw,
      ``RelayCode.exists_relayGaussianCorrelation,
      ``RelayCode.relayGaussianCorrelations_bddAbove,
      ``RelayCode.relayGaussianCorrelationSq_ge,
      ``RelayCode.relayGaussianCorrelations_le_one,
      ``RelayCode.relayGaussianCorrelationSq_le_one,
      -- Lemma 4 & Lemma 5
      ``lemma_4_step_algebra,
      ``unit_vector_combination,
      ``riemann_right_sum_antitone_sq,
      ``lemma_4_first,
      ``lemma_4_deficit,
      ``lemma_4_gaussian_equality,
      ``lemma_5_part1,
      ``lemma_5_part2,
      ``lemma_5_part3,
      ``RelayCode.relayProbeMMSE_le,
      ``conditionalMean_minimizes_sqError,
      ``block_sqError_inf_minimizer,
      ``block_sqError_inf_attained_and_eq_conditionalMean,
      ``block_sqError_inf_eq_conditionalMean,
      ``RelayCode.relay_output_sq_integrable_prior,
      ``RelayCode.relayProbeMMSE_eq_conditionalMean,
      ``RelayCode.relayProbe_conditionalMeanError_le,
      ``RelayCode.relayProbe_jointLaw_prior,
      ``RelayCode.relaySlice_sq_integrable,
      ``probeRisk_eq_integral_awgnMMSE,
      ``RelayCode.relayProbe_risk_eq_fibreAverage,
      ``relayProbe_fresh_extension,
      ``awgnMI_ne_top,
      ``RelayCode.relayProbe_conditionalInformation_finite,
      ``RelayCode.relayProbe_conditionalMeanError_le_prior,
      ``finiteConditionalIMMSE,
      ``RelayCode.relayProbe_conditionalIMMSE,
      ``RelayCode.lemma_5_part1_on_codewords,
      ``awgnMMSE_pos_of_noAtoms,
      ``RelayCode.relaySlice_awgnMMSE_pos,
      ``RelayCode.relayProbe_conditionalMeanError_pos,
      ``log_gaussian_density,
      ``awgn_conditionalEntropy,
      ``RelayCode.relaySlice_llr_volume_integrable,
      ``RelayCode.relaySlice_entropyAfterProbe,
      ``lintegral_shifted_gd,
      ``gaussianProbeReference_kl,
      ``RelayCode.relaySlice_entropyRelativeTo_average,
      ``RelayCode.relayProbe_normalized_conditionalEntropy,
      ``klDiv_compProd_eq_integral_of_density,
      ``awgnMargDensity_pos,
      ``awgnMargDensity_le,
      ``awgnMarg_eq_withDensity,
      ``awgnPosterior_apply,
      ``awgnJoint_swap_eq_awgnPosterior,
      ``awgnPosterior_gaussianKL_integral,
      ``RelayCode.relayProbe_expectedGaussianKL,
      ``RelayCode.relayProbe_gaussianKL_at_risk,
      ``RelayCode.relayProbeKappa_identity,
      ``RelayCode.lemma_5_part2_on_codewords,
      ``relayProbeHistory_logLikelihood,
      ``relayProbeHistory_likelihood_factor,
      ``relayProbeHistoryStatistic_gaussian,
      ``relayProbeHistory_map_eq_withDensity,
      ``relayProbeHistoryStatistic_observationLaw,
      ``relayProbeHistoryJoint_eq_compProd,
      ``relayProbeHistoryJoint_eq_withDensity,
      ``relayProbeHistoryPosterior_eq_withDensity,
      ``relayProbeHistoryJoint_swap_eq_posterior,
      ``relayProbeHistoryMarg_eq_withDensity,
      ``relayProbeHistoryJoint_map_statistic,
      ``relayProbeHistoryMarg_map_statistic,
      ``relayProbeHistory_lintegral_posterior,
      ``relayProbeHistory_sqrt_snr,
      ``relayProbeHistory_sqError_statistic,
      ``relayProbeHistory_condExp_statistic,
      ``awgnPosterior_eq_volumeWithDensity,
      ``relayProbeHistory_posteriorDensity,
      ``relayProbeHistory_posteriorLog_eq,
      ``RelayCode.relayProbeHistory_entropy_prior,
      ``RelayCode.relayProbeHistory_finalCoupling,
      ``relayProbeHistoryJoint_zero,
      ``relayProbeHistory_information_zero,
      ``relayProbeHistoryStateJoint_map_statistic,
      ``relayProbeHistoryState_condExp_statistic,
      ``relayProbeHistoryState_disintegrate_statistic,
      ``RelayCode.relayProbeHistory_stateStatistic_prior,
      ``RelayCode.relayProbeHistory_riskStatistic_prior,
      ``RelayCode.relayProbeHistory_information_prior,
      ``relayProbeHistory_information_eq,
      ``relayProbeHistoryJoint_succ,
      ``relayProbeHistoryStateJoint_eq_compProd,
      ``relayProbeHistoryStateJoint_eq_posterior,
      ``RelayCode.relayProbeHistoryJoint_prior,
      ``relayProbeInnovationKernel_isMarkov,
      ``relayProbeInnovationKernel_apply,
      ``relayProbeInnovation_jointLaw,
      ``gam_finset_unit_linear_combination,
      ``compProd_state_independent_extension,
      ``relayProbeInnovation_coupled_independent,
      ``abs_integral_dot_le_sqrt_sqErrors,
      ``integral_dot_conditionalMean_eq,
      ``relayProbeTransport_risk_difference,
      ``integral_dot_state_mean_of_product,
      ``relayProbeTransport_step_correlation,
      ``stateGaussianJointCorrelations_sum_sq,
      ``klDiv_with_product_reference,
      ``awgn_output_divergence_add_information,
      ``relayProbeInnovationKernel_eq_awgnMarg,
      ``relayProbeInnovationKernel_divergence_add_information,
      ``relayProbeInnovation_integrated_divergence,
      ``relayProbeInnovation_kl_balance,
      ``relayProbeInnovation_transport_cost,
      ``gaussian_fresh_output_joint_kl,
      ``relayProbeInnovation_coupled_product,
      ``map_state_compProd_comap,
      ``relayProbeHistory_mmse_eq,
      ``RelayCode.measurable_relayProbeStateMean,
      ``RelayCode.relayProbeHistory_meanRisk_prior,
      ``awgnJoint_zero,
      ``awgnMarg_zero,
      ``awgnMI_zero,
      ``awgnPosterior_zero,
      ``relayProbeHistoryJoint_swap_eq_posterior_zero,
      ``relayProbeHistoryJoint_swap_eq_posterior_all,
      ``relayProbeInnovation_signal_correlation,
      ``relayProbeHistory_innovation_information,
      ``relayProbeHistory_information_increment_kl,
      ``conditionalGaussianT2_integrated_cost,
      ``awgnPosterior_nsq_integrable,
      ``awgnPosterior_centered_nsq_integrable,
      ``awgnPosterior_coord_integrable,
      ``RelayCode.relayProbeInformation_increment_lower,
      ``measurable_relayProbeInnovation_klDiv,
      ``klDiv_compProd_eq_lintegral_of_density,
      ``relayProbeInnovation_joint_kl_eq_lintegral,
      ``relayProbeHistory_innovation_kl_eq,
      ``awgnMMSE_zero_mean,
      ``relayProbeHistory_zero_meanRisk,
      ``RelayCode.relayProbeMeanRisk_eq_fibreAverage,
      ``relayProbeHistoryStateJoint_eq_posterior_zero,
      ``relayProbeHistoryStateJoint_eq_posterior_all,
      ``relayProbeHistoryStateJoint_succ,
      ``relayProbeHistoryStateJoint_innovation,
      ``relayProbeHistoryStateJoint_map_input,
      ``relayProbeHistoryState_transition_innovation,
      ``relayProbeInnovation_independent_history_step,
      ``RelayCode.relayProbeHistory_residual_prior,
      ``relayProbeHistoryState_condExp_all,
      ``RelayCode.relayProbeHistory_mean_coord,
      ``integrable_square_sub,
      ``integral_dot_sub_left_of_square,
      ``relayProbeTransport_projection_data,
      ``relayProbeInnovation_draw_oldHistory_law,
      ``relayProbeCoupledDraw_correlation_mean,
      ``relayProbeHistory_centered_fresh_moments,
      ``RelayCode.relayProbeHistory_innovation_kl_prior,
      ``RelayCode.relayProbeHistory_transportCost_prior,
      ``relayProbeCoupledDraws_independent,
      ``relayProbeCoupledDraws_map_tail,
      ``relayProbeCoupledDraws_map_head,
      ``relayProbeCoupledDraws_covariance_family,
      ``stateGaussianJointCorrelations_final_step,
      ``condDistrib_pushforward_sample,
      ``condEnt_pushforward_sample,
      ``RelayCode.compressed_priorLaw,
      ``RelayCode.compressed_relay_observable_law,
      ``RelayCode.compressed_relay_freshProbe_law,
      ``RelayCode.compressed_priorRateMI,
      ``RelayCode.actualCodewordSlice_jointLaw,
      ``RelayCode.actualCodewordCorrelations_eq,
      ``conditionalMeanRisk_pushforward_sample,
      ``RelayCode.compressed_relayProbeMeanRisk,
      ``RelayCode.compressed_relayProbeInformation,
      ``RelayCode.compressed_relayProbeInitialEntropyPower,
      ``awgnMMSE_le_affine,
      ``relaySyntheticLaw_extension,
      ``relaySyntheticLaw_swapFresh,
      ``RelayCode.relaySynthetic_probeNoise_independent,
      ``RelayCode.relaySynthetic_observations_lintegral,
      ``RelayCode.relaySynthetic_factorized_lintegral,
      ``RelayCode.relayProbeHistory_correlation_prior,
      ``RelayCode.relayProbeScalarJoint_prior_disintegrate,
      ``RelayCode.relayProbeActualPosterior_jointLaw,
      ``RelayCode.relayProbeActualPosterior_mean_ae,
      ``integral_sub_log_exp_le_klDiv,
      ``gaussian_dot_log_mgf,
      ``gaussian_klDiv_ge_sq_mean,
      ``RelayCode.relayProbe_finiteTransport_prior,
      ``RelayCode.relayProbe_transport_first,
      ``RelayCode.relayProbe_transport_inequalities,
      ``RelayCode.relayProbe_information_square_bound,
      ``RelayCode.relayProbe_information_sublevel_on_codewords,
      ``RelayCode.relayProbe_transport_gaussian_equality,
      ``RelayCode.relayProbe_transport_actualCodewords,
      ``RelayCode.relayProbe_transport_gaussianEquality_actualCodewords,
      ``RelayCode.relayProbe_informationSquare_actualCodewords,
      ``RelayCode.relayProbe_informationSublevel_actualCodewords,
      ``condIndepFun_of_product_disintegration,
      ``factorizedDensity_product_disintegration,
      ``RelayCode.relaySynthetic_condIndep_codeword,
      ``condExp_eq_of_condIndepFun,
      ``RelayCode.relaySynthetic_posterior_tower,
      ``integral_euclidean_gam_one,
      ``RelayCode.relaySynthetic_observation_condMean,
      ``RelayCode.relaySynthetic_shift_unbiased,
      ``RelayCode.relayLinearResidual_power,
      ``RelayCode.relaySynthetic_conditionalInformation_B,
      ``RelayCode.relaySynthetic_probe_given_relay_and_synthetic,
      ``RelayCode.relaySynthetic_information_cost,
      ``relayEmulated_reference_swap,
      ``relayEmulated_kl_chain,
      ``klDiv_compProd_eq_integral_of_ne_top,
      ``relayEmulated_standardized_transport,
      ``relayEmulated_extend_transport,
      ``relayEmulated_extend_transport_of_finite,
      ``RelayCode.relayEmulated_actual_jointLaw,
      ``RelayCode.relayEmulated_actual_posteriorMean,
      ``RelayCode.relayProbeScalar_entropy_prior,
      ``RelayCode.relayProbeScalar_gaussianReference_kl,
      ``RelayCode.relayEmulated_actual_referenceKL,
      ``relayConditionalMean_pullback,
      ``relayEmulated_fresh_condMean_zero,
      ``relayEmulated_finite_kl_split,
      ``relayEmulated_error_bound,
      ``relayEmulated_conditional_mean_cost,
      ``relayEmulated_shift_posterior_cost,
      ``relayEmulated_orthogonal_input,
      ``relayEmulated_centered_extension_error,
      ``RelayCode.relayEmulated_physical_kl_split,
      ``RelayCode.relayEmulated_physical_conditionalPosterior,
      ``RelayCode.relayEmulated_physical_transport,
      ``RelayCode.relayEmulated_physical_shift_error,
      ``RelayCode.relayCodewordProbe_comap,
      ``RelayCode.relayEmulated_physical_centers,
      ``RelayCode.relayEmulated_channel,
      -- Lemma 6, Lemma 7 & Lemma 8
      ``lemma_6_factorization,
      ``lemma_6_unbiased,
      ``lemma_6_info_cost,
      ``lemma_7_gaussian_posterior,
      ``lemma_7_emul_error,
      ``trialPsi_sub_le,
      ``nsq_trialMean_le,
      ``lemma_8_trial_decoder,
      ``lemma_8_trial_decoder_on_support,
      ``isPost_trial_gaussian,
      ``lemma_8_trial_decoder_gaussian,
      -- Proposition 1, Theorem 1, Theorem 2 reduction
      ``proposition_1,
      ``cmi_eq_integral_condDistrib,
      ``cmi_eq_condAwgnMI,
      ``conditionalGaussian_deficit_compare,
      ``RelayCode.priorRateMI_eq_actualCodeword,
      ``RelayCode.relayCodeProfile_of_perSnrTest,
      ``theorem_1_strict_gap,
      ``capacity_bound_of_no_profile,
      ``theorem_1_capacity,
      ``theorem_2_bin_reduction,
      ``theorem_2_capacity,
      -- Operational per-SNR test, capacity bounds, and benchmark interval
      ``relayTrial_of_centered,
      ``RelayCode.relayPerSnrTest_on_codewords,
      ``RelayCode.compressed_relayProbeKappa_of_injective,
      ``RelayCode.relayPerSnrTest_actualCodewords,
      ``RelayCode.relayCodeProfile_operational,
      ``relayParams_admit_bit_capacity,
      ``theorem_1_operational,
      ``theorem_2_operational,
      ``benchmarkRelayParams_values,
      ``corollary_1_benchmark,
      ``AveragePowerRelayCode.expurgate,
      ``achievable_of_average_power_slack,
      ``rpcLabelOutputLaw_probability,
      ``gaussianBinaryRpcCoding_zero,
      ``benchmark_rpc_capacity_lower,
      ``corollary_1_certified_benchmark
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
