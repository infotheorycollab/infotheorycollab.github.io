import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Defs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogBounds
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.AcyclicBrooks
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLists
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PrescribedAlphabets
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2OverlappingThreshold
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2PeelingCutoff
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoReverseMatching
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPoissonMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoDisjointLog
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoNeighborhoodCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialParity
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityForestBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCenteredOrders
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetLowerBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStars
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarMoment
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverCleanup
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationActualStarExposure
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConditioning
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationAtomMass
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationDemandCover
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationOperationalCover
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationExecutionCap
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationInitialSampling
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageArithmetic
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationEfficientCover
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalDependency
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoEndpointLimits
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapGeometry
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCoarseCycleBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSmallOverlapRate
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityMatchingRank
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoInvolutionMatching
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetBalancedUpper
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalPoisson
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoLargeOverlapRate
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialCandidates
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAgreementTerm
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSecondMoment
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingGeometry
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortVertexCycles
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityMatchingCycleCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverImplementation
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationIntegerSearch
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationLabelBitRuntime
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationImageTable
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationResidualTable
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FHLTInitialRecurrence
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.AlonSubpolynomial
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SparsePackingPrinted
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SpectralPowerCapacity
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SpectralFamilyGrowth
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SchattenBlockBarrier
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem5Final
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAgreementFiber
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoConcentrationAssembly
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoHighShortCycleTerm
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingProbability
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMiddleOverlap
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialSupportCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortPairCycles
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRestrictedMatching
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRefinedCycleCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoFiniteFibers
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortSupportRatio
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoFinal
import Lean.Util.CollectAxioms

/-!
# Sperner Capacity of Random Tournaments

This entry point checks the manuscript's formalized results and intermediate lemmas. The
statement-by-statement verification map in `paper/sperner-capacity-directed-graphs/REVIEW.md`
records which complete numbered results have been matched and replayed.
-/

open Lean InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs in
run_cmd do
  let results : List Name := [
    -- Cited-input non-vacuity checks
    ``tvDistPoisson_nonneg,
    ``chenStein_nontrivial_witness,
    ``harrisSrinivasan_empty,
    ``harrisSrinivasan_nontrivial_witness,
    ``isWeaklySelfBoundingVertex_const,
    ``dichromatic_edgeless_le,
    ``abgmm_bound_nonneg,
    ``abgmm_nontrivial_witness,
    ``marton_univ_witness,
    -- Certified log bounds
    ``log_three_halves_bounds,
    ``log_three_bounds,
    ``log_five_fourths_bounds,
    ``log_five_bounds,
    -- Theorem 1 & Theorem 3
    ``length_two_code_injective,
    ``lengthTwo_code_arc_reversing,
    ``lengthTwo_code_image_equivalence,
    ``edgeReversal_probability_exact,
    ``edgeInvolution_strict_representative_count,
    ``support_edgeReversal_probability,
    ``lengthTwoInvolutionCandidates_choose_support,
    ``lengthTwoZ_expectation,
    ``lengthTwoZ_pos_le_maxSelfConverseOrder,
    ``lengthTwoZ_pos_le_spernerMaxCode,
    ``lengthTwoMu_log_symmetric,
    ``lengthTwoMu_log_threshold_identity,
    ``lengthTwoNu_log_bounds,
    ``lengthTwoNu_log_threshold_identity,
    ``lengthTwoZ_tv_le_of_dependency_bounds,
    ``lengthTwoCandidate_prob,
    ``lengthTwoNeighbor_independent,
    ``lengthTwoZ_tv_le,
    ``fraction_powersetCard_inter_ge_le,
    ``lengthTwo_b1_le,
    ``partialReversal_iff_satisfiesParity,
    ``partialReversalTests_domain_injOn,
    ``partialReversalTests_image_injOn,
    ``boolProb_satisfiesParity,
    ``boolProb_satisfiesParity_le_of_forest_subset,
    ``lengthTwoMu_log_center_bound,
    ``lengthTwoNu_log_center_bound,
    ``tendsto_lengthTwoEtaN_zero,
    ``tendsto_lengthTwoXn_div_log,
    ``eventually_lengthTwo_window_dominates,
    ``lengthTwoCenteredOrder_tendsto,
    ``eventually_lengthTwoCenteredOrder_size,
    ``maxSelfConverseOrder_le_W2,
    ``choose_two_eq_lengthTwoI_add_R,
    ``non_involutive_cycle_reduction,
    ``involution_pair_saving,
    ``thm1_chen_stein_poisson_step,
    ``fullAlphabet_iff_permCover,
    ``star_exposure_tail_step,
    ``card_missed_threshold_mul_choose_le,
    ``perm_fresh_image_count,
    ``perm_fresh_image_after_restriction,
    ``permProb_forall_eq_prod,
    ``permProb_conditional_forall_eq_prod,
    ``permProb_conditional_forall_le_star,
    ``incidentDemands_card,
    ``residualDemand_incidentDegree_eq_filter,
    ``demandLeaf_injOn_of_all_missed,
    ``choose_ratio_le_pow,
    ``prob_missed_threshold_le,
    ``perm_exposure_with_fixed_leaf,
    ``mem_starReverseLabels_iff_missed,
    ``perm_oriented_star_filter_le,
    ``singlePermProb_actual_star_le,
    ``permProb_actual_star_le,
    ``permProb_condition_eq_card_ratio,
    ``permProb_conditional_residual_degree_le,
    ``permCanonicalEvent_demandStarAssignments,
    ``residualDemand_degree_eq_of_starAgreement,
    ``highDegree_iff_exists_starAtom,
    ``highDegreeStarAtoms_unique,
    ``highDegreeStarAtoms_sum_prob,
    ``perm_stage_of_atom_mass,
    ``highDegreeStarAtoms_sum_by_center,
    ``highDegreeStarAtoms_domain_mass_le,
    ``singlePermProb_image,
    ``permProb_image,
    ``permProb_actual_residual_degree_le,
    ``permProb_residual_degree_le,
    ``permProb_residual_degree_and_image_le,
    ``highDegreeAtom_domain_mem,
    ``highDegreeAtom_card_le,
    ``highDegreeStarAtoms_fixed_image_mass_le,
    ``highDegreeStarAtoms_one_range_mass_le,
    ``highDegreeStarAtoms_range_mass_le,
    ``highDegreeAtom_intersects_of_mem_closedNhd,
    ``highDegreeAtom_closedNhdMass_le,
    ``perm_stage_of_uniform_tails,
    ``coverStage_star_exp_bound,
    ``permConcreteStage_data,
    ``permConcreteStage,
    ``directedDemandCover_of_permutationLLL,
    ``directedDemandCover_and_fullAlphabet_threshold,
    ``residualArcTest_correct,
    ``residualDegreeScan_correct,
    ``findBadStarCenter_none_iff,
    ``findBadStarCenter_scan_some,
    ``permClosedNhdMass_product_criterion,
    ``highDegreeStarAtom_probability_pos,
    ``highDegreeStarAtoms_swap_total_le,
    ``mem_swapAtomDomains,
    ``swapAtomDomains_length_le,
    ``permutationSwapLaw_zero_event,
    ``permutationSwapLaw_continuation_tendsto_zero,
    ``permutationSwapExpectedIterations_empty,
    ``selectHighDegreeStarAtom_sound,
    ``selectHighDegreeStarAtom_complete,
    ``highDegreeStarSwapping_expectedIterations_le,
    ``permConcreteStage_swap_runtime,
    ``allWithLookupCount_correct,
    ``residualArcTestWithLookupCount_correct,
    ``residualDegreeFullScanLookups_le,
    ``coverStagePermCount_le,
    ``coverStage_scanLookups_le,
    ``swapAtomDraws_le,
    ``permutationSwapExpectedActiveLookups_le,
    ``coverStageCount_lt_initialDegree,
    ``coverStageExpectedBudget_le,
    ``activeAtomDrawCount_le,
    ``coverStage_expectedOperationBudget,
    ``permutationSwapStoppedMass_monotone,
    ``permutationSwapStoppedMass_sum_add_active,
    ``permutationSwapStoppedMass_normalized,
    ``permutationSwapStoppedLaw_stops,
    ``coverStage_stoppedLaw_budget,
    ``coverStage_potential_budget,
    ``permConcreteStage_data_exact,
    ``permConcreteStage_swap_runtime_exact,
    ``coverStage_stoppedLaw_budget_exact,
    ``StoppedCoverState.mem_support_advanceDistribution,
    ``StoppedCoverStep.output_residual_le,
    ``stoppedCoverStep_exists,
    ``StoppedCoverPlan.degree_after_cap,
    ``StoppedCoverPlan.accumulatedLength_le,
    ``StoppedCoverPlan.completedCoverLaw_covers,
    ``StoppedCoverPlan.completedCoverLaw_length_le,
    ``StoppedCoverPlan.expected_graphReads_le,
    ``StoppedCoverPlan.expected_labelDraws_le,
    ``demandCleanupColorWithCount_correct,
    ``demandCleanupColorWithCount_graph_le,
    ``directedDemandCover_stoppingLaw,
    ``directedDemandCover_stopped_and_fullAlphabet,
    ``rationalTournamentBalance_spec,
    ``rationalTournamentBalance_small_fraction,
    ``stoppedCoverStep_rational_parameters,
    ``directedDemandCover_rational_stoppingLaw,
    ``rationalStageLength_test_integer,
    ``rationalStageThreshold_test_integer,
    ``stage_integer_power_size_le,
    ``integerStageLength_eq,
    ``integerStageThreshold_eq,
    ``integerStageThreshold_operands_size_le,
    ``StoppedCoverPlan.cleanupCost_le,
    ``StoppedCoverPlan.expectedCompleteCost_le_polynomial,
    ``directedDemandCover_expected_cost,
    ``directedDemandCover_integer_implementation,
    ``labelBitWidth_bounds,
    ``labelExpectedBitBlocks_le,
    ``label_with_rejection_normalized,
    ``labelRejection_output_mass,
    ``labelRejection_expected_bits_le,
    ``uniformFiniteSample_from_label_index,
    ``swapPermutationImageTable_eq,
    ``residualDemandTable_num_entries,
    ``residualDemandTable_get,
    ``expectedSequentialCost_le,
    ``permutationExecutionLaw_invariant,
    ``permutationExecutionLaw_degree_le,
    ``permutationExecutionLaw_degree_le_cutoff,
    ``permutationSwapLaw_zero_from_draws,
    ``demandCleanupColor_correct,
    ``demandMatchingPermutation_correct,
    ``mem_demandArcList,
    ``demandArcList_length_le,
    ``demandCleanupSchedule_covers,
    ``le_coverStageLength_iff,
    ``coverStageThreshold_le_iff,
    ``residualDemand_append_edge_iff,
    ``residualDemand_append_degree,
    ``permCover_bind_residual,
    ``eventually_lengthTwoWindow_size,
    ``eventually_lengthTwoMu_le_rpow_of_window,
    ``eventually_lengthTwo_b1_lt_of_window,
    ``eventually_lengthTwo_centered_mean_errors,
    ``lengthTwoMu_lowerOrder_tendsto,
    ``lengthTwo_means_upperExcludedOrder_tendsto,
    ``parityComponentVertices_nonempty,
    ``paritySaturatedComponents_weight_le,
    ``paritySaturatedComponents_twice_card_le,
    ``paritySaturatedComponents_mem_targets,
    ``parityComponents_rank_ge,
    ``parityMatching_twice_card_le,
    ``parityMatching_saturated_cover,
    ``parityMatching_rank_ge,
    ``boolProb_satisfiesParity_pair_le,
    ``isParityMatching_involutionMatchingTests,
    ``lengthTwoCandidateMatchingTests_isMatching,
    ``lengthTwoCandidateMatchingTests_edge_support,
    ``lengthTwoCandidateEvent_iff_satisfiesMatching,
    ``lengthTwoPoisson_zero_error,
    ``lengthTwo_critical_poisson_limit,
    ``eventually_lengthTwo_highOverlap_savings,
    ``eventually_lengthTwo_highAgreement_term_le,
    ``lengthTwo_witness_cases,
    ``lengthTwo_no_involution_witness_prob_le,
    ``lengthTwo_upper_tail_prob_le,
    ``lengthTwoZ_second_moment_eq,
    ``lengthTwoZ_second_moment_le,
    ``lengthTwoZ_zero_prob_le,
    ``lengthTwoMatching_action_eq,
    ``partialReversalShortVertices_subset_overlap,
    ``partialReversalShortVertices_fixed_unique,
    ``partialReversalShortVertices_of_pair_return,
    ``parityMatching_saturated_count_le,
    ``parityMatching_twoCycles_le_common,
    ``boolProb_satisfiesParity_le_of_saturated,
    ``partialReversalTests_card,
    ``partialReversal_saturated_mem_overlap,
    ``partialReversal_singleton_transposition,
    ``partialReversal_prob_le_of_saturated,
    ``mem_partialReversalOverlap,
    ``partialReversal_saturated_card_le,
    ``partialReversal_prob_le_of_overlap,
    ``eventually_lengthTwo_smallOverlap_term_le,
    ``partialReversal_double_ne_swap,
    ``parallelReversals_agree_order,
    ``partialInvolution_agreement_closed,
    ``eventually_lengthTwo_endpoint_orders,
    ``eventually_lengthTwo_critical_eq_upper,
    ``eventually_lengthTwo_two_endpoint_orders,
    ``lengthTwo_concentration_prob_of_bad_events,
    ``lengthTwo_order_error,
    ``eventually_lengthTwo_b2_bound,
    ``eventually_lengthTwo_nonInvolutive_bound,
    ``thm1_lengthTwo_involution_count_limit,
    ``thm1_lengthTwo_concentration,
    ``thm1_lengthTwo_poisson_limit,
    ``lengthTwoAgreement_support_partition,
    ``lengthTwoAgreementFiber_card_le_powers,
    ``lengthTwoCandidate_joint_prob_le_of_shared_counts,
    ``lengthTwoRestrictedMatching_card_le,
    ``lengthTwoCandidate_joint_prob_le,
    ``partialReversal_component_shortPair_iff,
    ``partialReversal_smallComponent_shortEndpoints,
    ``partialReversal_saturated_card_le_refined,
    ``partialReversal_prob_le_refined,
    ``eventually_lengthTwo_middleOverlap_term_le,
    ``lengthTwoPartialCandidate_overlap_card_le_powers,
    ``lengthTwoCandidates_short_support_ratio,
    ``lengthTwo_sum_le_nested_fibers,
    ``eventually_lengthTwo_highShortCycle_term_le,
    ``multistage_telescoping_bound,
    ``fullAlphabet_lower_bound_exponent,
    ``thm3_part2_random_lower,
    ``thm3_part2_random_lower_real,
    ``permCover_of_degree_reduction,
    ``demandClosedStar_intersecting_centers,
    ``demandClosedStar_center_vertex_pairs,
    ``permutationCover_boundedDemandDegree,
    ``balanced_fullAlphabet_upper_of_cover,
    -- Lemma 1 & Theorem 2
    ``lambdaK_bounds,
    ``heteroStep_bernoulli,
    ``heteroStep_exact_exp,
    ``lemma1_hetero_finner,
    ``lemma1_hetero_finner_lists,
    ``peeling_inequality,
    ``spernerMaxCode_one_tournament,
    ``disjoint_rho_bound,
    ``peeling_cutoff_exponent,
    ``thm2_part1_disjoint_threshold,
    ``thm2_part1_prescribed_alphabets,
    ``thm2_part2_overlapping_threshold,
    ``thm2_part3_growing_length_cutoff_direct,
    -- Theorem 4 & Theorem 5
    ``four_div_e_interval,
    ``occurrence_mask_entropy_bound,
    ``thm4_part1_finite_envelope,
    ``thm4_part1_expSpernerCapacity,
    ``thm4_part2_concentration,
    ``thm4_part2_concentration_finite,
    ``thm4_part3_alon_equivalence,
    ``thm4_part3_subpolynomial_boost,
    ``thm4_part3_iff_subpolynomial,
    ``tournament_transitive_subtournament,
    ``deterministic_slice_lower_bound,
    ``discretization_sandwich_group,
    ``discretization_sandwich_tail,
    ``thm5_all_length_discretization_union,
    ``spernerMaxCode_supermult,
    ``spernerMaxCode_mono_len,
    ``spernerLogRate_ge_logEnvelope_sub,
    ``rate_endpoint_grid,
    ``thm5_tournament_endpoint_tests,
    ``fixedLength_logRate_tail,
    ``logEnvelope_tournament_tail,
    ``efron_stein_vertex_blocks,
    ``InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.efronStein_one,
    ``short_injective_bad_union,
    ``thm5_at_cutoffs,
    ``thm5_simultaneous_all_length_concentration,
    ``thm5_simultaneous_all_length_sup,
    -- Theorem 6 & Proposition 2
    ``expSpernerCapacity_le_fittingRank,
    ``pattern_compatibility_prob_le,
    ``prop2_abgmm_fitting_rank_barrier,
    ``fooling_kronecker,
    ``greedy_packing_fittingRank_le,
    ``quasirandom_avg_out,
    ``quasirandom_avg_in,
    ``quasirandom_embedding,
    ``exp_neg_add_exp_le,
    ``hoeffding_pair_prob_le,
    ``randomTournament_quasirandom_prob,
    ``thm6_part1_sparse_packing,
    ``thm6_part1_sparse_packing_exact,
    ``fhltSeq_rec,
    ``fhltSeq_existsUnique,
    ``fhltMatrix_isFooling,
    ``fhltMatrix_rank,
    ``fhltMatrix_weights,
    ``fhltTheta_strictAnti,
    ``fhltTheta_certified_intervals,
    ``fhltTheta_small_prime_values,
    ``fhltTheta_tendsto_half,
    ``fhltMatrix_packingExponent_tendsto,
    ``thm6_part2_fhlt_family,
    ``thm6_part3_explicit_log3_2,
    -- Proposition 1
    ``prop1_part1_acyclic_obstruction,
    ``prop1_part2_weight_two,
    ``prop1_part2_c3_attainment,
    ``prop1_part3_directed_brooks,
    ``prop1_weight_le_three_le_log3_two,
    -- Theorem 7
    ``psiKL_strictMono,
    ``psiKL_ge_two_mul_sq,
    ``caro_wei_indep_set,
    ``thm7_part2_deterministic_product,
    ``thm7_part2_half_prob,
    ``thm7_part2_marton_turan_tail,
    ``thm7_part3_family_size_barrier,
    ``thm7_part1_spectral_duality,
    ``thm7_part1_compact_hausdorff,
    ``SubmultTournamentBound.ofManuscript,
    ``powerRegToSubmultTournamentBound,
    ``IsoSubmultDiGraphBound.ofManuscript,
    ``powerReg_preserves_lower_bound,
    ``thm7_family_size_log2_threshold,
    ``thm7_family_size_power_threshold,
    ``spectralPoint_tournamentBound,
    -- Theorem 8
    ``thm8_part1_sperner_le_sfp,
    ``thm8_part1_limsup_le_fittingRank,
    ``thm8_part2_convex_collapse,
    ``two_log3_three_halves_interval,
    ``thm8_part3_c3_nontrivial,
    ``thm8_part3_nonconvex_barrier,
    ``thm8_part4_block_power_rank_barrier
  ]
  for result in results do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
