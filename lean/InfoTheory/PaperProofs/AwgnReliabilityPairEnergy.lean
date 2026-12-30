import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianDistanceDominance
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.CitedInputs
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSphereMeasure
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighRatePhase
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighRateSlopeRegimes
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.PowerMonotonicity
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighSnrAndDelsarte
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeVerified

/-!
# Spherical Pair-Energy Theory for the Low-Rate AWGN Reliability Function

Top-level entry module for the Lean 4 proofs accompanying the manuscript. The
review ledger records the scope of each numbered result.

- **Lemma 1** (Gaussian tail, spherical cap, two-cap lens, Rankin `2m` bound):
  `lemma1_gaussian_tail`, `lemma1_spherical_cap`, `lemma1_two_cap_lens_empty`,
  `lemma1_spherical_cap_probability`, `lemma1_two_cap_lens_probability`,
  `lemma1_two_cap_lens_subset`, `onUnitSphere_eq_of_innerProd_ge_one`, `lemma1_rankin_2m`.
- **Lemma 2** (Fixed-dimensional spherical shortening):
  `lemma2_spherical_shortening`.
- **Theorem 1** (Cone-conditioned pair-energy equivalence and universal saturation at `F = 2`):
  `cone_denom_pos`, `pair_saddle_identity`, `gamma0_exact_identity`, `psiP_ge_psiUniv`,
  `Fstar_bounds`, `psiUniv_eq_top_of_ge_two`, `theorem1_cone_pair_energy_of_coordinate_law`.
- **Corollary 1** (Unconditional coverage of Gallager's expurgated branch, unique `P_cone`,
  uniform `ln 2` ceiling and high-SNR limit):
  `muP_branch_ratio_strictAnti`, `corollary1_branch_coverage_of_coordinate_law`.
- **Proposition 1** (Subcode averaging and Schoenberg PD kernel converse):
  `proposition1_subcode_averaging`, `proposition1_G_slope`, `proposition1_pd_kernel`.
- **Theorem 2** (Four-way `R_0` identity, exact high-rate determination `G± = R_0 - R`
  on `[R_crit, ∞)`, sharp phase separation, and slope `≤ -1` bound):
  `theorem2_R0_fourway`, `tendsto_sphereExpTilt`, `theorem2_high_rate_phase`,
  `theorem2_slope_bound`, `theorem2_slope_bound_sufficient_conditions_of_coordinate_law`.
- **Lemma 3** (Pairwise-distance dominance via Gaussian covariance interpolation):
  `smoothMax_drift_diffusion_eq`, `lemma3_distance_dominance`.
- **Theorem 3** (Global power monotonicity `F±/P`, `√P`-Lipschitz continuity, downward
  expurgated-tightness propagation, and two-sided scaling sandwich):
  `theorem3_power_monotonicity`, `theorem3_downward_propagation`,
  `theorem3_power_sandwich_of_coordinate_law`.
- **Theorem 4** (Uniform finite-block spherical-packing reduction, high-SNR and joint limits,
  and exact equivalence to all-dimensions SCW sharpness):
  `theorem4_finite_block_packing`, `theorem4_high_snr_limit`, `theorem4_scw_equivalence`.
- **Lemma 4** (Strong duality `D(n, s) = D_poly(n, s)` and hard-to-soft LP transfer):
  `lemma4_weak_duality`, `lemma4_strong_duality`, `lemma4_hard_to_soft_lb`,
  `lemma4_hard_to_soft_ub`.
- **Theorem 5** (Unconditional `Θ(√R)` spherical Delsarte LP obstruction):
  `tendsto_U_KL_and_J_SCW`, `theorem5_delsarte_gap`.

External published theorems cited in the manuscript are passed as explicit hypothesis
structures in `CitedInputs.lean` (never global Lean `axiom` declarations).
-/

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open Lean in
run_cmd do
  for result in #[
      -- Lemma 1
      ``lemma1_gaussian_tail,
      ``lemma1_spherical_cap,
      ``lemma1_two_cap_lens_empty,
      ``lemma1_spherical_cap_probability,
      ``lemma1_two_cap_lens_probability,
      ``lemma1_two_cap_lens_subset,
      ``onUnitSphere_eq_of_innerProd_ge_one,
      ``lemma1_rankin_2m,
      -- Lemma 2
      ``lemma2_spherical_shortening,
      -- Theorem 1
      ``cone_denom_pos,
      ``pair_saddle_identity,
      ``gamma0_exact_identity,
      ``psiP_ge_psiUniv,
      ``Fstar_bounds,
      ``psiUniv_eq_top_of_ge_two,
      ``theorem1_cone_pair_energy,
      ``spherical_disintegration_input_of_coordinate_law,
      ``theorem1_cone_pair_energy_of_coordinate_law,
      -- Corollary 1
      ``muP_branch_ratio_strictAnti,
      ``corollary1_certificate_interval,
      ``cone_certificate_of_expurgated_interval,
      ``corollary1_branch_coverage,
      ``corollary1_branch_coverage_of_coordinate_law,
      -- Proposition 1
      ``proposition1_subcode_averaging,
      ``proposition1_G_slope,
      ``proposition1_pd_kernel,
      -- Theorem 2
      ``union_bound_Gn_le_Fn,
      ``random_code_pair_energy_le_of_marginal,
      ``theorem2_R0_fourway,
      ``tendsto_sphereExpTilt,
      ``theorem2_high_rate_phase,
      ``theorem2_slope_bound,
      ``theorem2_cutoff_line_agreement,
      ``theorem2_slope_bound_sufficient_conditions,
      ``theorem2_slope_bound_sufficient_conditions_of_coordinate_law,
      -- Lemma 3
      ``awgnLikelihood_eq_exp,
      ``PeML_eq_reference_likelihood_sup,
      ``gaussianSoftMax_bounds,
      ``tendsto_gaussianSoftMax_lintegral,
      ``hasDerivAt_gaussianSoftMax_affine,
      ``hasDerivAt_gaussianSoftMax_weighted_affine,
      ``gaussianSoftMax_weighted_affine_exp_bound,
      ``standardGaussian_integrationByParts_of_exp_bound,
      ``awgnRefLaw_coordinate_integrationByParts,
      ``gaussianAffineScores_weighted_coordinate_data,
      ``gaussianAffineScores_weighted_integrationByParts,
      ``hasDerivAt_gaussianCovarianceCoefficients,
      ``hasDerivAt_gaussianCovarianceOffset,
      ``innerProd_gaussianCovarianceCoefficients,
      ``innerProd_gaussianCovarianceCoefficientsDeriv,
      ``hasDerivAt_gaussianCovarianceScores,
      ``hasDerivAt_gaussianCovarianceExpectation,
      ``hasDerivAt_gaussianCovarianceExpectation_interior,
      ``gaussianCovarianceDerivative_weighted_contraction,
      ``hasDerivAt_gaussianCovarianceExpectation_gram,
      ``gaussianCovarianceExpectation_deriv_nonneg,
      ``continuousOn_gaussianCovarianceExpectation,
      ``gaussianCovarianceScores_zero,
      ``gaussianCovarianceScores_one,
      ``gaussianCovarianceExpectation_zero,
      ``gaussianCovarianceExpectation_one,
      ``tendsto_awgn_smooth_likelihood_expectation,
      ``smoothMax_drift_diffusion_eq,
      ``lemma3_distance_dominance,
      -- Theorem 3
      ``awgnMinError_sqrt_neg_log_power,
      ``Fn_sqrt_power_comparison,
      ``reliability_sqrt_power_comparison,
      ``awgn_project_half_with_distance,
      ``awgn_scaled_conditional_error_le,
      ``awgn_finite_power_transfer_of_code,
      ``awgn_finite_power_transfer_normalized,
      ``awgn_isoperimetric_power_transfer,
      ``theorem3_unique_Pmin,
      ``theorem3_expurgated_equality_intervals,
      ``theorem3_strict_improvement_propagates,
      ``theorem3_power_monotonicity,
      ``theorem3_downward_propagation,
      ``theorem3_power_sandwich,
      ``theorem3_power_sandwich_of_coordinate_law,
      -- Theorem 4
      ``exists_awgn_likelihood_maximizing_code,
      ``awgnRefLaw_map_innerProd,
      ``awgnRefLaw_real_innerProd_ge,
      ``awgnRefLaw_real_innerProd_gt,
      ``awgn_pairwise_likelihood_event_le,
      ``awgn_maximizing_decoder_avg_union_bound,
      ``awgnMinError_le_pairEnergy,
      ``packing_union_lb,
      ``exists_half_indices_le_twice_average,
      ``awgn_restrict_code,
      ``awgn_exists_half_subcode,
      ``awgn_binary_likelihood_split_le,
      ``awgn_pair_conditional_error_ge_gaussian_tail,
      ``sqNorm_gaussianSphereLift,
      ``sqDist_le_gaussianSphereLift,
      ``binary_test_expurgated_lift,
      ``theorem4_finite_block_packing,
      ``theorem4_high_snr_limit,
      ``theorem4_scw_equivalence,
      -- Lemma 4
      ``lemma4_weak_duality,
      ``exists_probabilityMeasure_with_moments,
      ``delsarte_optimal_measure,
      ``Fplus_le_quarter,
      ``lemma4_strong_duality,
      ``lemma4_hard_to_soft_lb,
      ``lemma4_hard_to_soft_ub,
      -- Theorem 5
      ``tendsto_U_KL_and_J_SCW,
      ``theorem5_delsarte_gap,
      -- CitedInputs sanity
      ``J_SCW_pos,
      ``U_KL_pos] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
