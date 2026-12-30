import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCodeLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDegradation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianResidualLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeakLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianNoiseFloor
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFrobeniusBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTowerTrace
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianChannelMmse
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDecoderEstimator
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongDecoderEstimator
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRankBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalChannel
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ConditionalTrace
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTraceLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodCovariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskIdentity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRisk
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationCapacity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExponentialMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyDeficit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedTowers
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.FiniteGainDifferentiation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDerivativeBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorScore
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorRiskDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorRiskFlux
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorScoreDomination
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskScoreMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAveragedRiskDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskFluxIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalMmseDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianConcreteMmseDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceSquareContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalGradient
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceCoreExact
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRegularityTransfer
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAmplitudeDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMonomialMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorProductMoment
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCoordinateIntegral
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCenteredChannel
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalCentering
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCenteredMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPolynomialMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongProjection
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedFrobenius
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.RfzComparison
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CoreEngine
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.XpmProperties
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.UniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ExpansionCorner
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionGronwall
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionOde
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionWiring
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ClosedFormHighSnr
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.SliceOde

/-!
# Dual-SNR I-MMSE Converses for Gaussian Source Broadcast with Bandwidth Mismatch

Guarded entry module for `paper/gaussian-source-bc-bandwidth-mismatch/main.tex`.

## Paper-to-Lean Correspondence

* **Cited External Inputs (`CitedInputs.lean`)**:
  - `DualSnrModel` / `DualSnrImmseInput`: Guo–Shamai–Verdú (2005, Thm. 2) vector I-MMSE,
    Payaró–Palomar (2009, Thm. 5, eq. (46)) diagonal-channel Hessian, and Guo–Wu–Shamai–Verdú
    (2011, Props. 7 & 9) smoothness/boundary continuity.
  - `SvzWynerZivInput`: Shamai–Verdú–Zamir (1998, Thm. 2.1) / Wyner (1978) systematic
    uncoded-plus-Wyner–Ziv achievability.
* **Lemma 1 (`lem:regularity`, `Regularity.lean`)**:
  - Two-step `L²`-decoder and radial-encoder clipping on the original sample space:
    `lemma1_clipping_reduction_same_sample`, `JsccCode.clipped_sample`
  - Dual-SNR Hessian derivative identities (eq. (12)): `lemma1_dual_snr_derivatives`
* **Gaussian code laws (`GaussianCodeLaw.lean`)**:
  - Positive finite-block distortion and a zero-power code witness:
    `JsccCode.distortion_pos`, `exists_silent_gaussian_code`
  - Unit Gaussian noise rotation and the algebraic regression identity:
    `gaussian_observation_noise_split`, `gaussian_auxiliary_residual_identity`
* **The actual posterior (`GaussianObservations.lean`)**:
  - Gaussian auxiliary observations and their conditional covariance blocks:
    `dualSnrObservation_measurable`, `dualSnrCovarianceEntries_stronglyMeasurable`,
    `dualSnrCovarianceBlock_posSemidef`
  - Total covariance and conditional moments of an independent Gaussian residual:
    `conditionalCovariance_total`, `conditional_awgnNoise_moments`
  - Degraded coupling with fresh Gaussian noise and conditional expectation transfer:
    `degradedSnrObservation_jointLaw`, `condExp_comp_of_measurePreserving`, `condExp_prod_fst`
  - Actual independent Gaussian residual for the strong-output regression and the
    zero-channel-SNR source covariance and MMSE:
    `dualSnrResidual_independent`, `dualSnrStrongOutput_affine_residual`,
    `dualSnrSourceCovariance_zero`, `dualSnrSourceMmse_zero`
  - Identification of the auxiliary weak observation with the scaled physical
    receiver output in the joint law: `dualSnrWeakObservation_eq_scaledReceiverLaw`
  - Actual strong and weak posterior covariance comparisons used for compression:
    `dualSnrStrongPosteriorCovariance_block_posSemidef`,
    `dualSnrSourceCovariance_degraded_posSemidef`
  - Conditional-mean optimality and the strong-output energy bound:
    `conditionalTrace_integral_le_estimatorMse`, `dualSnrStrongOutput_energy_le`
  - Gaussian likelihood, normalized posterior, and continuous fixed-observation moments
    used in Appendix A: `gaussianObservationJoint_hasDens`, `gaussianObservationPosterior_isProbability`,
    `gaussianObservationJoint_disintegrate`, `gaussianObservation_condExp_eq_posterior`,
    `gaussianObservationPosterior_integral_eq_ratio`, `continuous_gaussianObservation_normalizedMoment`
  - Actual diagonal channel and its two-SNR slice, including the three posterior blocks:
    `dualSnrDiagonalObservation_jointLaw`, `dualSnrDiagonalObservation_eq_slice`,
    `dualSnrDiagonalSigma_eq_slice`, `dualSnrDiagonalCovariance_slice_blocks`
  - Fixed-gain posterior covariance, exponential moments before and after centering, the
    likelihood envelope and its fixed-observation affine-line derivative:
    `gaussianObservation_condCov_eq_likelihood`, `dualSnrDiagonalCovariance_ae_eq_likelihood`,
    `dualSnrInput_exp_joint_energy_integrable`, `dualSnrCenteredInput_exp_joint_energy_integrable`,
    `dualSnrCenteredDiagonalLaw_exp_energy_integrable`, `integrable_sqn_pow_mul_exp`,
    `gaussianLikelihood_le_exp_envelope`, `integrable_exp_neg_mul_sqn`,
    `hasDerivAt_gaussianLikelihood_moment_line`. The exact diagonal score, observation-coordinate
    derivative, and their flux relation are checked. A standard finite-dimensional calculus lemma
    gives the full derivative from continuous coordinate partials. The normalized posterior-law
    Jensen and score-moment inequalities give the local moment bounds for averaged differentiation.
    The normalized posterior mean has a covariance derivative in an observation direction.
    Its evidence-weighted square has the exact posterior-score derivative at a fixed observation.
    The observation-coordinate flux derivative gives its difference from the covariance square.
    A common integrable observation envelope controls the weighted square and its gain derivative,
    so its derivative can be integrated in the positive gain coordinate. The integrable
    observation flux disappears on integration, yielding the negative expected posterior
    covariance square as the gain-coordinate derivative of the expected conditional variance.
    The same derivative holds for the actual packed code prior. The expected covariance squares
    are jointly continuous on bounded gain boxes, giving the full derivative at positive gains
    and its expression along differentiable gain paths. On the two-SNR slice this gives
    all three printed MMSE derivative identities in terms of the actual covariance blocks.
    The same slice transfers any positive-gain differentiability order to both normalized traces.
    Amplitude-coordinate score derivatives and the prior monomial and posterior product bounds
    supply supporting steps for the all-order regularity argument.
    The fixed-gain expected conditional variance
    has the normalized likelihood integral representation
    `gaussianObservation_expectedVariance_eq_weightedMoments`, and the Gaussian channel
    information is the output entropy minus noise entropy by
    `gaussianObservation_jointInformation_eq_entropyDiff`. The corresponding power-constrained
    capacity bound is `gaussianObservation_jointInformation_le_capacity`. The integrated posterior mean square
    varies continuously under an integrable likelihood envelope by
    `continuous_gaussianObservation_meanSquareIntegral`. The actual clipped code has the required
    prior moment, and its expected diagonal covariance entries agree with the likelihood
    variances by `dualSnrDiagonalPrior_exp_energy_integrable` and
    `dualSnrDiagonalCovariance_integral_diag_eq_observationVariance`.
    Integrated diagonal posterior variance is continuous for uniformly bounded gains by
    `continuousOn_diagonalGaussian_expectedVariance`. For the actual two-SNR source and channel
    MMSEs, `dualSnrMmse_continuousOn`, `dualSnrMmse_tendsto_channelZero`, and
    `dualSnrMmse_tendsto_sourceZero` prove joint continuity on nonnegative rectangles and both
    zero-gain limits.
  - Strong-output centering preserves the observation sigma-algebra and posterior
    covariance blocks: `dualSnrCenteredObservation_channel_eq`,
    `dualSnrCenteredSigma_eq`, `dualSnrCenteredCovariances_ae_eq`. The full diagonal channel
    has the centered prior and independent standard Gaussian noise, and retains its full
    posterior covariance by `dualSnrCenteredDiagonalObservation_jointLaw` and
    `dualSnrCenteredDiagonalCovariance_ae_eq`.
  - Affine estimator bounds for the actual channel and both physical decoders:
    `dualSnrChannelMmse_le_linear`, `integral_sourceEstimator_linearRefinement`,
    `dualSnrSourceMmse_weak_le`, `dualSnrStrongPosteriorMmse_le`
  - Integrated rank projection bounds for the actual source and strong posteriors:
    `dualSnrCovariance_integrated_rank_bound`, `dualSnrStrongPosterior_integrated_rank_bound`
* **Theorem 1 (`thm:core`, `CoreEngine.lean` + `MatrixPsd.lean`)**:
  - Full part (b) for the actual Gaussian code: `theorem1_part_b_actual`.
  - Part (a) weighted channel-covariance derivative identity and integral bound (eq. (13)):
    `theorem1_part_a_deriv_identity`, `theorem1_part_a`
  - Entropy deficit expressed by Gaussian-reference relative entropy and contraction under
    Gaussian smoothing: `gaussianSmoothed_kl_energy_identity`,
    `gaussianMehler_map_std`, `gaussianMehler_kl_le`
  - Part (b) exact noise floor given `(S,X,H)`, the split of `B`, and the positive
    semidefinite block with `B₁` for the actual observations (`GaussianNoiseFloor.lean`):
    `dualSnrStrongOutput_conditionalNoiseFloor`, `dualSnrChannelCovariance_noiseSplit`,
    `dualSnrCovarianceBlock_noisePeeled`, `dualSnrChannelCovariance_residual_posSemidef`
  - Part (b) covariance comparisons in `DualSnrModel`: `theorem1_part_b`,
    `theorem1_part_b_rank_proj`
  - Finite trace and Frobenius moments of the actual covariances and integrability of
    the deficit product for radially bounded encoders: `dualSnrCovariance_integrability`
  - Pointwise and integrated Frobenius comparisons for the actual clipped-code covariances:
    `dualSnrCovariance_pointwise_bound`, `dualSnrCovariance_integrated_bound`
  - Actual pointwise sharpening using an observation-measurable rank-`n` orthogonal projection:
    `dualSnrCovariance_rank_refinement`
* **Theorem 2 (`thm:universal`, `UniversalBound.lean`)**:
  - Finite-`(k, n)` universal outer bound and closed-form `Φ₀(w)`:
    `theorem2_finite_code`, `integral_Phi0`
  - Closure to `AchievableRegion2 P N1 N2 b` (eq. (21)):
    `theorem2_universal_outer_bound`
* **Theorem 3 (`thm:exp-corner`, `ExpansionCorner.lean`)**:
  - Part (a) exact `K`-user strong-user-optimal corner for all `b ≥ 1`:
    `strong_user_corner_converse_pair`, `theorem3_part_a_exact_corner`
  - Part (b) unavoidable cliff discontinuity as `N₂ ↓ N₁`:
    `theorem3_part_b_cliff`
* **Proposition 1 (`prop:rfz-gap`, `RfzComparison.lean` + `ExpansionCorner.lean`)**:
  - Part (a) exact RFZ/TDS evaluation at `D₁ = d₁` and positive gap (eqs. (24)–(25)):
    `proposition1_part_a`
  - Part (b) strict concavity of `τ ↦ h(τ; D₁)` and finite maximizer for `D₁ ∈ (d₁, 1)`:
    `proposition1_part_b`
  - Part (c) open-neighborhood improvement of Theorem 2 over RFZ/TDS:
    `proposition1_part_c`
* **Lemma 2 (`lem:rank-proj`, `XpmProperties.lean` + `MatrixPsd.lean`)**:
  - Part (a) degree-1 homogeneity, monotonicity, strict concavity, derivative of `b x_+(M, d)`,
    and closed form at `b = 1/2`: `xPlus_homog`, `xMinus_homog`, `xPlus_strictMono_M`,
    `xPlus_strictAnti_d`, `xMinus_strictAnti_M`, `xMinus_strictMono_d`,
    `b_mul_xPlus_strictConcaveOn`, `hasDerivAt_b_mul_xPlus`, `xPlus_half_eq`, `xMinus_half_eq`
  - Part (b) Fischer–AM–GM–Jensen rank-`n` projected variance bounds (eqs. (29)–(30)):
    `lemma2_part_b_QA_upper`, `lemma2_part_b_QA1_lower`
  - Integrability of the projected logarithms under positivity and the trace and
    log-determinant integrability hypotheses: `projected_trace_log_integrable`
* **Theorem 4 (`thm:comp-ode`, `CompressionGronwall.lean` + `CompressionOde.lean` + `CompressionWiring.lean`)**:
  - Pointwise rank sharpening with the actual conditional strong-receiver covariance:
    `dualSnrStrongPosterior_projection_bound`
  - Part (a) concavity/supergradient of `Ψ₀(s, M)/(1+s)`, `λ_u ∈ L¹(0, w)`, per-`t` concave-Gronwall
    integration step, Tonelli outer bound (eq. (33)), and Appendix B.1 `b_m → b` / `ε ↓ 0` closure:
    `Psi0_div_concaveOn`, `lambdaPsi0_supergradient`, `lambdaPsi0_le_inv_sqrt`,
    `AdmissibleSubsolution.lam_integrable`, `theorem4_part_a_gronwall_step`,
    `theorem4_part_a_gronwall_core`, `liminf_lambdaPsi0_ge`, `W_ratio_mono_of_le`
  - Part (b) exact barrier and scalar slice IVP: `barrier_ineq_iff`, `barrier_holds_at_d1`,
    `exists_linear_lift_subsolution`, `exists_exact_slice_ode`, `exists_exact_slice_subsolution`,
    `exists_perturbed_slice_subsolution`, `exists_subsolutions_near_optimal_first_distortion`.
    The operational deductions use the comparison inequality via
    `theorem4_part_b_slice_exclusion` and `theorem4_part_b_open_nbhd`.
  - Part (c) exact consistency at `b = 1`: `theorem4_part_c_b_eq_one`
  - Appendix C strict convexity of `d(s)`, piecewise-linear subsolution verification (eq. (42)),
    and exact polynomial root certification: `dFn_strictConvexOn`, `pl_segment_valid`,
    `poly_root_cert_xPlus`
* **Corollary 1 (`cor:closed-highsnr`, `ClosedFormHighSnr.lean`)**:
  - Expected trace of the posterior covariance difference on the actual degraded coupling
    and pointwise trace bound with an orthogonal projection:
    `dualSnrDegradedPosterior_integral_trace`, `trace_projection_mul_le_trace_sub_add`
  - Observation-measurable weighted tower and the projected expectation bound on the
    actual degraded coupling: `integral_trace_mul_condExp_projection`,
    `dualSnrDegradedPosterior_projection_integral_le`
  - Part (a) closed-form compression averaging outer bound (eq. (39)) and explicit rational witness
    `D₂ > 161/200` at `(1/2, 3, 1, 16/3)`: `corollary1_closed_form_averaging`,
    `corollary1_rational_witness`, `benchmark_params_exact`
  - Part (b) uniform high-SNR multiplicative penalty `γ(b, κ) > 1` (eq. (40)):
    `gammaMaster_set_nonempty`, `gammaConst_gt_one`, `corollary1_high_snr_penalty`
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required : Array Name := #[
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma1_clipping_reduction,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma1_clipping_reduction_same_sample,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.JsccCode.clipped_sample,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.JsccCode.distortion_pos,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_silent_gaussian_code,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussian_observation_noise_split,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussian_auxiliary_residual_identity,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrObservation_measurable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovarianceEntries_stronglyMeasurable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovarianceBlock_posSemidef,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.conditionalCovariance_total,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.conditional_awgnNoise_moments,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.degradedSnrObservation_jointLaw,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.condExp_comp_of_measurePreserving,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.condExp_prod_fst,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrResidual_independent,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongOutput_affine_residual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrSourceCovariance_zero,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrSourceMmse_zero,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrWeakObservation_eq_scaledReceiverLaw,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongOutput_conditionalNoiseFloor,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrChannelCovariance_noiseSplit,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovarianceBlock_noisePeeled,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrChannelCovariance_residual_posSemidef,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovariance_integrability,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongPosteriorCovariance_block_posSemidef,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrSourceCovariance_degraded_posSemidef,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.conditionalTrace_integral_le_estimatorMse,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongOutput_energy_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrChannelMmse_le_linear,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integral_sourceEstimator_linearRefinement,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrSourceMmse_weak_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongPosteriorMmse_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_measurable_projection_trace_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.idempotent_matrix_rank_eq_of_trace,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovariance_rank_refinement,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalObservation_jointLaw,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalObservation_eq_slice,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalSigma_eq_slice,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalCovariance_slice_blocks,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integral_trace_mul_condExp_projection,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.projected_trace_log_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_condCov_eq_likelihood,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalCovariance_ae_eq_likelihood,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_expectedVariance_eq_weightedMoments,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalPrior_exp_energy_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonalCovariance_integral_diag_eq_observationVariance,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.continuousOn_diagonalGaussian_expectedVariance,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrMmse_continuousOn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrMmse_tendsto_channelZero,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrMmse_tendsto_sourceZero,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianLogDet_le_trace_tangent,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianTrace_ge_of_logDet_lower,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationPosterior_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_mean_square_le_weighted_second,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.continuous_gaussianObservation_meanSquareIntegral,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_jointInformation_eq_entropyDiff,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_jointInformation_le_capacity,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrInput_exp_joint_energy_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredInput_exp_joint_energy_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredDiagonalLaw_exp_energy_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integrable_sqn_pow_mul_exp,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianLikelihood_le_exp_envelope,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integrable_exp_neg_mul_sqn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianSmoothed_kl_energy_identity,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianMehler_map_std,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianMehler_kl_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDegradedPosterior_projection_integral_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_gaussianLikelihood_moment_line,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussian_weightedIntegral,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_gaussianLikelihood_observation_coordinate,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussian_rawScore_eq_neg_fluxDerivative,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasFDerivAt_of_finite_coordinate_derivatives,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integral_mean_sq_le_integral_sq,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.posteriorMeanSquare_score_abs_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_gaussianPosterior_mean_observation,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussianWeightedMeanSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussianRiskFlux,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianLikelihood_residualSq_le_exp_envelope,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianDrift_sq_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianScore_sq_mul_likelihood_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_posteriorMeanSquare_score_le_weightedMoments,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussian_prior_sqn_pow_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussian_prior_coordinate_prod_sq_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianScore_sq_le_sqn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianScore_coordinate_sq_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianWeightedMeanSquare_score_le_envelope,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussian_averagedMeanSquare_score,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.measurable_diagonalGaussianWeightedCovarianceSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianWeightedCovarianceSquare_le_fourthMoments,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.diagonalGaussianRiskFlux_and_covarianceSquare_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussian_averagedMeanSquare_covarianceSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_diagonalGaussian_expectedVariance_covarianceSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDiagonal_integral_covarianceSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_dualSnrDiagonal_expectedVariance,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.continuousOn_diagonalGaussian_expectedCovarianceSquare,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasFDerivAt_dualSnrDiagonal_expectedVariance,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_dualSnrDiagonal_expectedVariance_along,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrMmse_derivative_identities,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_b_actual,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrMmse_contDiffOn_of_diagonal,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_amplitudeGaussian_weightedIntegral,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_amplitudeGaussian_posteriorMoment,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integrable_one_add_sqn_pow_mul_exp,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianInputMonomial_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_weightedPosteriorProduct_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integral_coordinateDerivative_eq_zero,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_integral_eq_of_coordinateFlux,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredObservation_channel_eq,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredSigma_eq,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredCovariances_ae_eq,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredDiagonalInput_eq_append,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredDiagonalObservation_eq_shift_add,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredDiagonalObservation_jointLaw,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCenteredDiagonalCovariance_ae_eq,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongPosterior_projection_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovariance_integrated_rank_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrStrongPosterior_integrated_rank_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationJoint_hasDens,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationEvidence_pos,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationPosterior_equivalent,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationPosterior_isProbability,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationJoint_disintegrate,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservation_condExp_eq_posterior,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.continuous_gaussianObservation_weightedIntegral,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.continuous_gaussianObservation_normalizedMoment,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gaussianObservationPosterior_integral_eq_ratio,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovariance_pointwise_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrCovariance_integrated_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dualSnrDegradedPosterior_integral_trace,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.trace_projection_mul_le_trace_sub_add,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma1_dual_snr_derivatives,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_a_deriv_identity,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_a,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_b,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem1_part_b_rank_proj,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem2_finite_code,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem2_universal_outer_bound,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.integral_Phi0,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.strong_user_corner_converse_pair,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem3_part_a_exact_corner,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem3_part_b_cliff,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_a,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_b,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.proposition1_part_c,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.b_mul_xPlus_strictConcaveOn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.hasDerivAt_b_mul_xPlus,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma2_part_b_QA_upper,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lemma2_part_b_QA1_lower,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.Psi0_div_concaveOn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lambdaPsi0_supergradient,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.lambdaPsi0_le_inv_sqrt,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.AdmissibleSubsolution.lam_integrable,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_a_gronwall_step,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_a_gronwall_core,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.liminf_lambdaPsi0_ge,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.W_ratio_mono_of_le,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.dFn_strictConvexOn,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.poly_root_cert_xPlus,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.pl_segment_valid,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.barrier_ineq_iff,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.barrier_holds_at_d1,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_linear_lift_subsolution,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_exact_slice_ode,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_exact_slice_subsolution,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_perturbed_slice_subsolution,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.exists_subsolutions_near_optimal_first_distortion,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_b_slice_exclusion,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_b_open_nbhd,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.theorem4_part_c_b_eq_one,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_closed_form_averaging,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_rational_witness,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.benchmark_params_exact,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.gammaConst_gt_one,
    `InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch.corollary1_high_snr_penalty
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
