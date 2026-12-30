import InfoTheory.PaperProofs.LccCosetPivotal
import InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport.PivotalSurvivors
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.EntropyAux
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Preliminaries
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ProductInequalities
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.PivotalRusso
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.FortuinKasteleyn
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.VariationalBound
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortBarrier
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.TrellisFlow
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32PhaseTransition
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.NoisyViewExtraction
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.VariationalEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.PathwidthEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32Branchwidth
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32Golay
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32EndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32MinorAndBsc
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32FullEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32Part4EndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealClosureEndToEnd

/-!
# Formalization of Constant-Rate Binary LCC Query Bounds

Guarded entry module verifying all 15 numbered lemmas, propositions, theorems, and corollaries of
`paper/lcc-constant-rate-query-bounds/main.tex` with zero `sorry` and standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.

## Paper-to-Lean Verification Map

* **Lemma 1 (Erasure-robust recovery & minimum distance):**
  `exists_seed_recovers_general`, `nonadaptive_lcc_weight_gt`, `adaptive_lcc_min_dist`,
  `adaptive_lcc_hamming_packing`, `adaptive_lcc_hamming_rate` (`Preliminaries`).
* **Lemma 2 (Katz–Trevisan hitting sets):**
  `exists_hitting_sets` (`Preliminaries`).
* **Lemma 3 (Coset-averaging pivotal lower bound `2 d(S) ≤ |S| + m₀(S)`):**
  `two_mul_minRecoveryLen_le` (`Preliminaries`), building on `LccCosetPivotal`.
* **Lemma 4 (Intermediate Cauchy–Schwarz pivotal bound):**
  `retainExpectation_pivotal_survivors_le` (`Preliminaries`).
* **Lemma 5 (Auxiliary entropy inequalities, Appendix A):**
  `four_mul_lt_binaryEntropy`, `binaryEntropy_lt_two_sqrt`,
  `one_sub_binaryEntropy_lt_chain`, `one_sub_abs_le_binaryEntropy`,
  `variational_strict_improvement` (`EntropyAux`).
* **Lemma 6 (Coordinatewise Finner inequality):**
  `discrete_gen_holder`, `finner_inequality` (`ProductInequalities`).
* **Lemma 7 (Less-noisy `BSC(α)`-to-`BEC(1 - (1 - 2α)²)` comparison & tensorization — finite and arbitrary discrete/countable `U`):**
  `lessNoisy_delta_concave`, `lessNoisy_single_letter`, `lessNoisy_tensorization`,
  `lessNoisy_tensorization_countable` (`ProductInequalities`).
* **Proposition 1 (Exponential pivotal-survivor Russo/Grönwall bound):**
  `hoeffding_binom_upper`, `pivotal_russo_gronwall`, `pivotal_russo_exp_bound`,
  `pivotal_russo_asymptotic` (`PivotalRusso`).
* **Theorem 1 (Fortuin–Kasteleyn coset identity, `BSC`-to-`BEC` domination & fractional blocker packing):**
  `fk_all_zero_max`, `fk_exact_identity`, `fk_stochastic_domination`, `fk_bsc_to_bec`,
  `fk_fractional_packing_bound`, `fk_uniform_packing_bound` (`FortuinKasteleyn`).
* **Theorem 2 (Variational `2-to-1` query lower bound for constant-rate binary LCCs — end-to-end):**
  `variational_nonadaptive_end_to_end`, `variational_adaptive_end_to_end`,
  `variational_strict_chain`, `extract_view_nonadaptive`, `extract_view_adaptive`,
  `query_tendsto_atTop_of_disjoint_views` (`VariationalEndToEnd`, `NoisyViewExtraction`),
  building on `variational_query_lower_bound` (`VariationalBound`).
* **Theorem 3 (Adaptive ideal-port barrier & Walsh leaf correlation bound — end-to-end):**
  `adaptive_ideal_port_barrier_end_to_end`, `adaptive_simultaneous_obstruction_end_to_end`,
  `exists_many_hitting_sets`, `leafSignedCorr_le_of_wStar`, `contractedWStar_le_wStar`,
  `contractedMinRecoveryLen_ge`, `nonadaptive_parseval_correlation_bound`,
  `nonadaptive_simultaneous_obstruction_end_to_end`, `adaptive_sub_loglog_converse_terms` (`IdealPortEndToEnd`, `NoisyViewExtraction`),
  building on `IdealPortBarrier`.
* **Proposition 2 (Idealness of `F₇`, `F₇*`, closure under binary linear `1`/`2`-sums, and unconditional `w*` multiplicativity; Seymour 1977 / Guenin 2001 cited externally):**
  `portClutter_lp_strong_duality`, `wStar_fullSubst_mul_unconditional`,
  `ideal_closure_lin_oneSum`, `ideal_closure_lin_twoSum`, `wStar_fullSubstCols_mul`
  (`IdealClosureEndToEnd`),
  building on `fano_port_ideal`, `fano_dual_port_ideal`, `ideal_closure_one_sum`,
  `ideal_closure_two_sum` (`IdealPortBarrier`).
* **Theorem 4 (Dual-trellis max-flow fractional blocker packing for bounded cut-width):**
  `dag_max_flow_min_cut_nat`, `dag_flow_path_decomp_nat`, `trellis_flow_packing` (`TrellisFlow`).
* **Corollary 1 (Adaptive query lower bound for bounded path-width binary LCCs — end-to-end, full-rank generator):**
  `markedViewHasCutWidthLe_subset`, `markedViewHasCutWidthLe_linearEquiv`,
  `exists_linearEquiv_of_fullRankGenerator`, `pathwidth_lcc_end_to_end` (`PathwidthEndToEnd`),
  building on `pathwidth_lcc_query_lb` (`TrellisFlow`).
* **Theorem 5 (`AG(3, 2)` / `L₇` matroid port phase transition, `bw(M_{r,k}) = 3`, `w*(M_{r,k}) = r (7/3)^k`, `Θ` `BEC`/`BSC` exact MAP-correlation scaling, Golay `G₂₄`, and arbitrary constant-branchwidth exponents via primal–dual GV base codes):**
  `ag32_branchwidth_le_three`, `ag32_not_branchwidth_le_two`, `fullSubst_branchwidth_le`,
  `series_branchwidth_le`, `hasBranchwidthLe_tripartition` (`Ag32Branchwidth`),
  `g24_self_dual`, `g24_min_dist_eight`, `g24_punctured_invariants`, `g24_branchwidth_le_nine` (`Ag32Golay`),
  `L7_exact_invariants`, `L7_branchwidth_le_three`, `Mrk_exact_invariants`, `L7_becBlockProb_eq`,
  `series_becBlockProb_le`, `ag32_bec_end_to_end`, `BMSChannel.mapErr_le_half_bhatt`,
  `ag32ComposeBMS_bhatt_le`, `ag32_bsc_end_to_end`, `exists_primal_dual_gv_base_code` (`Ag32EndToEnd`),
  `minor_branchwidth_le`, `branchwidth_congr_rank`, `linViewCorr_eq_one_sub_two_err`,
  `linViewErr_mapDec_eq`, `linViewErr_mapDec_le`, `linViewCorr_mapDec_ge`,
  `series_linViewMapErr_le`, `series_linViewMapCorr_ge`, `linViewBMS_fullSubst_eq`,
  `linViewBMS_fullSubst_bhatt_le` (`Ag32MinorAndBsc`),
  `seriesCols_minor_branchwidth_le`, `fullSubstCols_minor_branchwidth_le`,
  `Mrk_not_branchwidth_le_two`, `Mrk_wStar_eq`, `ag32_bec_theta_end_to_end`,
  `linViewBMS_L7_bhatt_step`, `ag32_bsc_map_corr_end_to_end` (`Ag32FullEndToEnd`),
  `iterCols_min_rec`, `series_iterCols_branchwidth_le`, `iterCols_becBlockProb_step`,
  `general_base_code_end_to_end`, `g24_end_to_end`, `gv_arbitrary_exponent_end_to_end` (`Ag32Part4EndToEnd`),
  building on `Ag32PhaseTransition`.
-/

namespace InfoTheory.PaperProofs.LccConstantRateQueryBounds

open InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

run_cmd do
  let targets : Array Lean.Name := #[
    -- EntropyAux (Lemma 5)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.four_mul_lt_binaryEntropy,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.binaryEntropy_lt_two_sqrt,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.one_sub_binaryEntropy_lt_chain,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.one_sub_abs_le_binaryEntropy,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.variational_strict_improvement,
    -- Preliminaries (Lemmas 1–4)
    ``InfoTheory.PaperProofs.LccCosetPivotal.exists_coset_weight_le,
    ``InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport.retainExpectation_pivotal_survivors,
    ``InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport.retainExpectation_recovery_length_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_seed_recovers_general,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.nonadaptive_lcc_weight_gt,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_lcc_min_dist,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_lcc_hamming_packing,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_lcc_hamming_rate,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_hitting_sets,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.two_mul_minRecoveryLen_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.retainExpectation_pivotal_survivors_le,
    -- ProductInequalities (Lemmas 6–7)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.discrete_gen_holder,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.finner_inequality,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.lessNoisy_delta_concave,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.lessNoisy_single_letter,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.lessNoisy_tensorization,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.lessNoisy_tensorization_countable,
    -- PivotalRusso (Proposition 1)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.hoeffding_binom_upper,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.pivotal_russo_gronwall,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.pivotal_russo_exp_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.pivotal_russo_asymptotic,
    -- FortuinKasteleyn (Theorem 1)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_all_zero_max,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_exact_identity,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_stochastic_domination,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_bsc_to_bec,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_fractional_packing_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fk_uniform_packing_bound,
    -- VariationalBound (Theorem 2 core)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.tvShift_conv_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.central_binom_overlap,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.cond_entropy_ge_one_sub_tv,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.finEntropy_ge_sum_one_sub_tv,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.one_sub_tvShift_subsetSumDist_ge,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.single_view_overlap_lower_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.disjoint_views_tv_exp_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.disjoint_views_entropy_contradiction,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.variational_query_lower_bound,
    -- IdealPortBarrier (Theorem 3 & Proposition 2 core)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.contraction_wStar_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.walsh_leaf_correlation_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.query_lb_from_exp_packing,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_simultaneous_obstruction,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_ideal_port_barrier,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fano_port_ideal,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fano_dual_port_ideal,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.wStar_fullSubst_mul,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ideal_closure_one_sum,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ideal_closure_two_sum,
    -- TrellisFlow (Theorem 4 & Corollary 1 core)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.dag_max_flow_min_cut_nat,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.dag_flow_path_decomp_nat,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.trellis_flow_packing,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.pathwidth_lcc_query_lb,
    -- Ag32PhaseTransition (Theorem 5 core)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_min_recovery_eq_three,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_wStar_eq_seven_thirds,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_any_two_blockers_intersect,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_poly_eq,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_identities,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_iter_decay,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_reaches_threshold,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.bms_bhatt_step,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_coset_W1_weights,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bsc_iter_decay,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.general_base_code_iter_decay,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.binaryEntropy_one_tenth_lt_half,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.arbitrary_small_branchwidth_exponent,
    -- NoisyViewExtraction (shared end-to-end infrastructure)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_generator_with_info_set,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.rate_le_one_sub_binaryEntropy_of_family,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.errProb_tail_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.leafSignedCorr_eq_mul_posteriorBias,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_uncond_corr_ge,
    -- VariationalEndToEnd (Theorem 2 end-to-end)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.extract_view_adaptive,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.extract_view_nonadaptive,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.query_tendsto_atTop_of_disjoint_views,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.variational_strict_chain,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.variational_adaptive_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.variational_nonadaptive_end_to_end,
    -- IdealPortEndToEnd (Theorem 3 end-to-end)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_many_hitting_sets,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.leafSignedCorr_le_of_wStar,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.contractedWStar_le_wStar,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.contractedMinRecoveryLen_ge,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_simultaneous_obstruction_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_ideal_port_barrier_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.nonadaptive_parseval_correlation_bound,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.nonadaptive_simultaneous_obstruction_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.adaptive_sub_loglog_converse_terms,
    -- PathwidthEndToEnd (Corollary 1 end-to-end)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.markedViewHasCutWidthLe_subset,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.markedViewHasCutWidthLe_linearEquiv,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_linearEquiv_of_fullRankGenerator,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.pathwidth_lcc_end_to_end,
    -- Ag32Branchwidth (Theorem 5 matroid branchwidth)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.hasBranchwidthLe_tripartition,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_branchwidth_le_three,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_not_branchwidth_le_two,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fullSubstCols_recovery_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fullSubstCols_blocker_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.seriesCols_recovery_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.seriesCols_blocker_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fullSubst_branchwidth_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.series_branchwidth_le,
    -- Ag32Golay (Theorem 5 extended binary Golay G₂₄)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.g24_self_dual,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.g24_min_dist_eight,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.g24_punctured_invariants,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.g24_branchwidth_le_nine,
    -- Ag32EndToEnd (Theorem 5 end-to-end M_{r,k} BEC/BSC + primal-dual GV)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.L7_exact_invariants,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.L7_branchwidth_le_three,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Mrk_exact_invariants,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.L7_becBlockProb_eq,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.series_becBlockProb_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.BMSChannel.mapErr_le_half_bhatt,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32ComposeBMS_bhatt_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bsc_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.exists_primal_dual_gv_base_code,
    -- Ag32MinorAndBsc (Theorem 5 minor-monotonicity + exact linear-view MAP-BSC bridge)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.matroidConn_minor_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.minor_branchwidth_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.branchwidth_congr_rank,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewCorr_eq_one_sub_two_err,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewErr_mapDec_eq,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewErr_mapDec_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewCorr_mapDec_ge,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.series_linViewMapErr_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.series_linViewMapCorr_ge,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewBMS_fullSubst_eq,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewBMS_fullSubst_bhatt_le,
    -- Ag32FullEndToEnd (Theorem 5 exact bw = 3, w* = r (7/3)^k, Θ BEC/BSC exact MAP correlation)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.seriesCols_minor_branchwidth_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fullSubstCols_minor_branchwidth_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Mrk_not_branchwidth_le_two,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Mrk_wStar_eq,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bec_theta_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linViewBMS_L7_bhatt_step,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bsc_threshold_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ag32_bsc_map_corr_end_to_end,
    -- Ag32Part4EndToEnd (Theorem 5 Part 4 end-to-end: general iterCols, G₂₄, arbitrary γ via GV)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.iterCols_min_rec,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.series_iterCols_branchwidth_le,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.iterCols_becBlockProb_step,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.general_base_code_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.g24_end_to_end,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.gv_arbitrary_exponent_end_to_end,
    -- IdealClosureEndToEnd (Proposition 2 end-to-end LP strong duality + binary linear 1/2-sums)
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.portClutter_lp_strong_duality,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.wStar_fullSubst_mul_unconditional,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.linPortClutter_ideal_iff,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.fano_ideal_extended,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ideal_closure_lin_oneSum,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ideal_closure_lin_twoSum,
    ``InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.wStar_fullSubstCols_mul
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LccConstantRateQueryBounds
