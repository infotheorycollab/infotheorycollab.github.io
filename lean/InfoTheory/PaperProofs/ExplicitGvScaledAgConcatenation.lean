import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.FactorialAndCoshTilt
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAndMoments
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateIndependent
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateDual
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateSeedCoefficient
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MomentLowerAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaIndependent
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaCayley
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleySeedAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.BinomialTails
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseTowerAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseLowRate
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseConstDelta
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyStrict
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleySampler
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ChernoffInfimum
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdThreshold
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateDecodingRadius
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateWeightTest
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MarkovConverse
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedy
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalSuffixLaw
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.SeedOptimality
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.SeedOptimalityOrder
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.SeedSampling
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.AgGeneratorSampling
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.AlgorithmScanCounts
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdAlgorithmCounts
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyEvaluationCount
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyPrimitiveCoordinates
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalScore
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyScoreHeight
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyInputPrecision
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaDecodingRadius
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaOperationalRadius
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.DyadicTilt
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GreedyScoreHeight
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaScoreHeight
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateBisection
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateConstruction
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateFailureConditioning
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalScorePrecision
import Lean.Util.CollectAxioms

/-!
# Guarded Entry Module: One-Inner-Code Scaled AG Concatenation

Imports and axiom-audits all formalized lemmas, propositions, and theorems for
`paper/explicit-gv-scaled-ag-concatenation/main.tex`:
- Lemma 1 (`lem:walsh`): `lemma1_walsh_Z`, `lemma1_walsh_ZBar`, `lemma1_walsh_ineqs`,
  `lemma1_pue_link`, `lemma1_dual_finrank`
- Lemma 2 (`lem:outer-count`): `lemma2_outer_count`, `lemma2_outer_count_half`
- Lemma 3 (`lem:cosh-tilt`): `lemma3_cosh_tilt`
- Lemma 4 (`lem:factorial`): `lemma4_factorial`
- Lemma 5 (`lem:cayley-build`): `cayley_least_degree_strict_spectral`
- Lemma 6 (`lem:walk-matrix`): `lemma6_rho_le`, `lemma6_walk_matrix`
- Proposition 1 (`prop:collision`): `prop1_algebraic_ids`, `prop1_collision_general`,
  `prop1_collision_slice`, `prop1_collision_tail`
- Theorem 1 (`thm:low-rate`): `exists_inner_code_low_rate`, `theorem1a_finite_failure`,
  `agCode_tWiseIndep`, `theorem1b_finite_failure`, `theorem1_injective_and_gmd_dist`,
  `theorem1b_cond_nonzero_le`, `lowRate_exists_failureParameters`,
  `lowRate_independent_tower`, `lowRate_dual_tower`, `lowRate_joint_tower`,
  `lowRate_multiplierSeedCoefficients_tendsto`, `scaledEncoder_unique_within_radius`,
  `lowRate_construction_with_decoding`, `lowRateBisectedTilt_logarithmic_precision`
- Theorem 2 (`thm:opt`): `theorem2a_weight_concentration`, `theorem2a_exponent_pos`,
  `cramer_iid_inner_lower_bound`, `theorem2a_moment_union_lb`, `theorem2b_rao_finite`,
  `theorem2b_comparison_ratios`, `agTower_momentUnion_eventually_lower`,
  `agTower_momentUnion_eventually_log_lower`, `lowRate_momentUnion_exponent`,
  `rao_support_log_lower`, `agTower_rao_eventually_log_lower`,
  `lowRate_rao_coefficient`, `lowRate_rao_support`, `agCode_support_log_eq_seed_length`,
  `lowRate_seedToRao_ratios_tendsto`, `lowRate_lowerOrderRatio_tendsto`, `lowRate_order_ge_ratio`,
  `seedComparison_example`
- Theorem 3 (`thm:const-delta`): `exists_inner_code_const_delta`, `theorem3b_seed_rate_bound`,
  `markovWalk_expect_eq_inner`, `theorem3c_markov_converse`, `theorem3c_markov_uniform_rate`,
  `constDelta_independent_tower`, `constDelta_cayley_tower`,
  `constDelta_cayley_seed_large_m`, `constDelta_cayley_seed_polyQ_limsup`,
  `constDelta_tower_gmd_recovers`, `cayleyRationalGenerators_spectral`
- Theorem 4 (`thm:converse`): `theorem4b_hp1_identity`, `chernoffSum_strict_right`,
  `theorem4_three_region_converse`, `agTower_converse_three_region`,
  `theorem4a_lowRate_converse_infimum`, `theorem4b_constDelta_full`
-/

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      -- Lemma 1
      ``lemma1_walsh_Z, ``lemma1_walsh_ZBar, ``lemma1_walsh_ineqs,
      ``lemma1_pue_link, ``lemma1_dual_finrank,
      -- Lemma 2
      ``lemma2_outer_count, ``lemma2_outer_count_half,
      -- Lemma 3 & Lemma 4
      ``lemma4_factorial, ``lemma3_cosh_tilt,
      -- Lemma 5 & Lemma 6
      ``lemma5_cayley_build_eigs, ``cayleyMatrix_spectral_bound,
      ``cayley_least_degree_strict_spectral, ``lemma6_rho_le, ``lemma6_walk_matrix,
      -- Proposition 1
      ``prop1_algebraic_ids, ``prop1_collision_general,
      ``prop1_collision_slice, ``prop1_collision_tail,
      -- Theorem 1
      ``exists_inner_code_low_rate, ``theorem1a_finite_failure,
      ``agCode_tWiseIndep, ``theorem1b_finite_failure,
      ``theorem1_injective_and_gmd_dist, ``theorem1b_cond_nonzero_le,
      ``lowRate_exists_failureParameters, ``lowRate_independent_tower,
      ``lowRate_dual_tower, ``lowRate_multiplierSeedCoefficients_tendsto,
      ``lowRate_lowerTail_tower, ``lowRate_joint_tower,
      ``lowerTailMultiplierFailure_condition_nonzero_le, ``rationalMomentOrder_eq,
      ``independentStrictFailure_le, ``agStrictFailure_condition_and_bound,
      ``rejectionSampling_symbol_mass, ``rejectionSampling_expected_bits_le,
      ``scaledEncoder_unique_within_radius, ``scaledEncoder_lowRate_normalized_halfDistance,
      ``lowRateBadWeight_iff, ``fairSuffixExpectation_eq_binary_average,
      ``rationalGreedyExtend_spec, ``gmdSweep_recovers,
      ``lowRatePrefixPotential_average, ``lowRatePrefixPotential_terminal,
      ``lowRateGreedyMatrix_spec, ``scaledGmdDecode_recovers, ``lowRate_radius_scales,
      ``lowRate_gmd_integer_cutoff, ``lowRate_uniform_radius_scales, ``lowRate_tower_gmd_recovers,
      ``lowRate_construction_with_decoding, ``lowRate_expected_sampling_bits_le, ``agSampleFromGenerator_spec,
      ``rationalGreedyExtendCounted_eq, ``gmdSweep_call_bound, ``scaledGmdDecodeCounted_spec,
      ``lowRatePrefixPotential_height,
      ``lowRateConditionalRow_dyadic_denominator, ``lowRate_dyadic_tilt,
      ``lowRateBisectedTilt_logarithmic_precision, ``lowRateAlgorithmTilt_spec,
      ``lowRateAlgorithmTilt_height, ``lowRateGreedyColumnSearch_cost, ``binaryColumnScan_suffix_count,
      -- Theorem 2
      ``theorem2a_weight_concentration, ``theorem2a_exponent_pos,
      ``cramer_iid_inner_lower_bound, ``theorem2a_moment_union_lb,
      ``theorem2b_rao_finite, ``theorem2b_comparison_ratios,
      ``agTower_momentUnion_eventually_lower, ``agTower_momentUnion_eventually_log_lower,
      ``lowRate_momentUnion_exponent, ``rao_support_log_lower,
      ``agTower_rao_eventually_log_lower, ``lowRate_rao_coefficient,
      ``lowRate_rao_support, ``agCode_support_log_eq_seed_length,
      ``lowRate_seedToRao_ratios_tendsto, ``lowRate_lowerOrderRatio_tendsto,
      ``lowRate_order_ge_ratio, ``seedComparison_ratios, ``seedComparison_example,
      -- Theorem 3
      ``exists_inner_code_const_delta, ``theorem3b_seed_rate_bound,
      ``markovWalk_expect_eq_inner, ``theorem3c_markov_converse,
      ``theorem3c_markov_converse_rate, ``theorem3c_markov_uniform_rate, ``constDelta_independent_tower,
      ``constDelta_cayley_tower, ``constDelta_cayley_seed_large_m, ``constDelta_cayley_seed_large_m_log_bound,
      ``constDelta_cayley_seed_polyQ_limsup, ``cayleyWalkBitsEquiv,
      ``cayleyMatrix_eq_uniform_edge_labels, ``cayleyPrimitiveEquiv_edge,
      ``strictOuterFailureMass_le, ``markovWalkProb_sum_one,
      ``cayleyPrimitiveSymbolEquiv_apply, ``constDeltaGreedyMatrix_spec,
      ``constDelta_halfDistance_eventually_ge, ``constDelta_gmd_integer_cutoff,
      ``constDelta_tower_gmd_recovers, ``constDelta_gmd_recovers_at_pole_fraction,
      ``constDeltaGreedyColumnSearch_cost, ``cayley_rational_greedy_bound,
      ``constDelta_tilt_precision_of_length, ``constDeltaLength_and_alphabet_bounds,
      ``constDeltaDimension_eventually_le_length,
      ``cayleyRationalGenerators_spectral, ``exists_cayley_rational_inputs,
      ``cayleyExpPartial_height, ``cayleyCosPartial_height, ``arctanPartial_height, ``cayleyGreedy_total_terms_le,
      ``cayleyRationalGenerators_count,
      ``cayleyThreshold_dyadic, ``unitReal_dyadic_approximation, ``cayleyRationalScore_height,
      ``cayleyGeneratorDyadicInputs_height,
      -- Theorem 4
      ``theorem4b_hp1_identity, ``chernoffSum_strict_right,
      ``theorem4_three_region_converse, ``agTower_converse_three_region,
      ``theorem4a_lowRate_converse_tower, ``theorem4b_constDelta_converse_tower,
      ``theorem4b_alphabet_lower_bound, ``theorem4a_lowRate_converse_infimum,
      ``theorem4b_constDelta_full] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axs}"
