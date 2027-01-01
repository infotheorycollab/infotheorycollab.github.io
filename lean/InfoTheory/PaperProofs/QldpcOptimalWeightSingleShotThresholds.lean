import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilings
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilingsEndToEnd
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Reduction
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Clifford
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5GlobalAssembly
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Compiler
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.MidpointSanov
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ShadowPercolation
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.LatticeAnimals
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelSsf
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelExpander
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelLimit
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.FtqcBarriers

/-!
# Single-Shot Quantum LDPC Codes: Minimum Check Weight and Circuit-Level Thresholds

Guarded top-level Lean 4 entry module for `paper/qldpc-optimal-weight-single-shot-thresholds/main.tex`,
covering all 11 numbered results:

- **Theorem 1 (`thm:rate-ceilings`):**
  - Part (a) (CSS ceilings `0` for `w ≤ 4`, `(w-4)(w-2)/(w^2+2)` for `w ≥ 5`, `1/9` at `w = 5`):
    `RateCeilings.thm_rate_ceilings_css`
  - Part (b) (Symplectic Projection Lemma, rank-strengthened `I9''`, exact LP duals `5/42` and
    `(w-3)(w-2)/(w^2+1)`, strict improvement over `(w-3)/(w+2)`, `w = 4` structural bounds,
    integral `(5, 42)` LP optimum, asymptotic `limsup` ceilings):
    `RateCeilings.symplectic_projection_lemma`, `RateCeilings.rank_strengthened_I9`,
    `RateCeilings.thm_rate_ceilings_noncss_limsup`, `RateDual.dual_three`, `RateDual.dual_four`,
    `RateDual.dual_wide`, `RateDual.strict_improvement_four`, `RateDual.strict_improvement_wide`,
    `RateDual.structural_four`, `RateDual.optimum`
- **Theorem 2 (`thm:weight5`):**
  `Weight5Reduction.EGamma_superadditive`, `Weight5Reduction.step2_zcheck_weight_le`,
  `Weight5Reduction.step5_mod2_cancellation_and_degrees`, `Weight5Reduction.distance_transport`,
  `Weight5Reduction.confinement_transport`, `Weight5Reduction.sequential_decoder_transport`,
  `Weight5Reduction.parallel_decoder_t0_boosting`
- **Corollary 1 (`cor:w5`):** `RateCeilings.cor_exact_min_weight_css`
- **Theorem 3 (`thm:midpoint-sanov`):**
  `MidpointSanov.hook_reduced_weight_le`, `MidpointSanov.half_degree_midpoint_split`,
  `MidpointSanov.binomial_sanov_tail`, `MidpointSanov.stage_location_count_le`,
  `MidpointSanov.shifted_data_block_le`, `MidpointSanov.stage_split_induction`,
  `MidpointSanov.final_decoding_margin`, `MidpointSanov.noisy_readout_margin`,
  `MidpointSanov.table2_benchmark_w5_v3`
- **Theorem 4 (`thm:shadow-perc`):**
  `ShadowPercolation.choose_le_betaFC_pow`, `ShadowPercolation.pow_sub_one_div_mono`,
  `ShadowPercolation.single_location_mgf_le`, `ShadowPercolation.shadow_bigstar`,
  `ShadowPercolation.greedy_cover_factor_le`, `ShadowPercolation.greedy_cover_partition_sum`,
  `ShadowPercolation.exists_shadow_threshold_pos`, `ShadowPercolation.geom_tail_sum_le`
- **Lemma 1 (`lem:exact-locality`):** `ExactLocality.lem_exact_locality`
- **Theorem 5 (`thm:spacetime-perc`):**
  `SpacetimePercolation.causal_cone_balance`, `SpacetimePercolation.causal_cone_diamond`,
  `SpacetimePercolation.exists_spacetime_threshold_pos`,
  `SpacetimePercolation.block_interleaved_konig_range`,
  `SpacetimePercolation.hgp_hook_syndrome_weight`,
  `SpacetimePercolation.hgp_gint_degree_le`,
  `SpacetimePercolation.telescoping_syndrome_potential`,
  `SpacetimePercolation.telescoping_unit_potential`
- **Theorem 6 (`thm:abel-expanders`):**
  `AbelExpanders.cQuadConsec_gt_half`, `AbelExpanders.cQuadConsec_le_ratio`,
  `AbelExpanders.cQuadConsec_attained`, `AbelExpanders.abel_summation_prefix`,
  `AbelExpanders.abel_summation_repeat_bound`, `AbelExpanders.abel_confinement_from_partition`,
  `AbelExpanders.distance_ge_floor_add_one`, `AbelExpanders.abel_ssf_intermediate_and_termination`,
  `AbelExpanders.abel_ssf_intermediate_weight`, `AbelExpanders.config_model_small_size_bound`;
  part (c) for all large `u`: `ConfigModelLimit.tendsto_union_bound`,
  `ConfigModelLimit.thm6c_expanders_exist` (simplicity of a random pairing is the cited
  hypothesis `ConfigModelLimit.SimplePairingLimit`, Bollobás 1980 and McKay 1985)
- **Theorem 7 (`thm:certified-thresholds`):**
  Exact integer weight-reduction constants certified in Lean by
  `Weight5Reduction.thm7c_wr56_exact_constants`; 450-digit directed-rounding transcendental
  interval enclosures certified by `paper/qldpc-optimal-weight-single-shot-thresholds/code/verify_paper.py`.
- **Theorem 8 (`thm:ftqc-barriers`):**
  `FtqcBarriers.readout_depth_ge_ceil_log`, `FtqcBarriers.per_round_depolarizing_coupling`,
  `FtqcBarriers.any_round_survival_distance_and_depth`,
  `FtqcBarriers.disjoint_volume_depth_bound`
- **Lemma 2 (`lem:convexity`):**
  `ExpanderConvexity.tendsto_fExp_zero_right`, `ExpanderConvexity.tendsto_fExpDeriv_zero_right`,
  `ExpanderConvexity.lem_convexity`
-/

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholds

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport

run_cmd
  for result in #[
      -- Theorem 1 & Appendix A
      ``RateDual.dual_three,
      ``RateDual.dual_four,
      ``RateDual.dual_wide,
      ``RateDual.ceiling_four,
      ``RateDual.ceiling_wide,
      ``RateDual.strict_improvement_four,
      ``RateDual.strict_improvement_wide,
      ``RateDual.structural_four,
      ``RateDual.feasible,
      ``RateDual.additional_checks,
      ``RateDual.optimum,
      ``RateCeilings.thm_rate_ceilings_css,
      ``RateCeilings.symplectic_projection_lemma,
      ``RateCeilings.rank_strengthened_I9,
      ``RateCeilings.thm_rate_ceilings_noncss_limsup,
      ``NonCssRateCeilings.greedy_distinct_pivots,
      ``NonCssRateCeilings.site_deletion_one_round,
      ``NonCssRateCeilings.lem_site_deletion,
      ``NonCssRateCeilings.siteCode_moore_bound,
      ``NonCssRateCeilings.siteCode_I3_from_deletion,
      ``NonCssRateCeilings.siteCode_WJ0_LP_rows,
      ``NonCssRateCeilingsEndToEnd.noncss_superlog_rows,
      ``NonCssRateCeilingsEndToEnd.thm_rate_ceilings_noncss_end_to_end,
      -- Theorem 2 & Theorem 7(c) exact constants
      ``Weight5Reduction.EGamma_superadditive,
      ``Weight5Reduction.step2_zcheck_weight_le,
      ``Weight5Reduction.step5_mod2_cancellation_and_degrees,
      ``Weight5Reduction.distance_transport,
      ``Weight5Reduction.confinement_transport,
      ``Weight5Reduction.sequential_decoder_transport,
      ``Weight5Reduction.parallel_decoder_t0_boosting,
      ``Weight5Reduction.thm7c_wr56_exact_constants,
      ``Weight5Clifford.dotProduct_applyCnot,
      ``Weight5Clifford.step5_cnot_mod2_cancellation,
      ``Weight5Clifford.binWeight_mulVec_le,
      ``Weight5Clifford.syndrome_conversion_bounds,
      ``Weight5Clifford.cnot_spread_weight_le,
      ``Weight5Clifford.confinement_transport_from_clifford,
      ``Weight5Clifford.sequential_decoder_transport_from_clifford,
      ``Weight5Clifford.parallel_decoder_t0_boosting_from_clifford,
      ``Weight5Clifford.tanner_graph_locality_transport,
      ``Weight5GlobalAssembly.combCnots_z_spread_all_ones,
      ``Weight5GlobalAssembly.step1_comb_degrees,
      ``Weight5GlobalAssembly.greedy_coloring_le_maxDeg_add_one,
      ``Weight5GlobalAssembly.step2_alternating_split_sum_cancel,
      ``Weight5GlobalAssembly.verticalChainCnots_x_spread_all_ones,
      ``Weight5GlobalAssembly.step3_thickening_weights_and_even_layers,
      ``Weight5GlobalAssembly.step4_step5_all_weights_and_degrees,
      ``Weight5GlobalAssembly.five_step_cnot_global_transport,
      ``Weight5GlobalAssembly.cylinder_component_bounds,
      ``Weight5GlobalAssembly.sum_EGamma_components_le,
      ``Weight5GlobalAssembly.global_blocklength_K_bound,
      ``Weight5Compiler.embedCnots_valid,
      ``Weight5Compiler.embedCnots_applyCnotX_outside,
      ``Weight5Compiler.embedCnots_applyCnotZ_outside,
      ``Weight5Compiler.embedCnots_applyCnotX_comp,
      ``Weight5Compiler.embedCnots_applyCnotZ_comp,
      ``Weight5Compiler.global_comb_z_spread,
      ``Weight5Compiler.global_vertical_x_spread,
      ``Weight5Compiler.extract_9_polynomial_bounds,
      ``Weight5Compiler.thm2_weight5_compiled_css_encoding,
      -- Corollary 1
      ``RateCeilings.cor_exact_min_weight_css,
      ``RateCeilings.cor_w5_achievability_wired,
      -- Theorem 3
      ``MidpointSanov.hook_reduced_weight_le,
      ``MidpointSanov.half_degree_midpoint_split,
      ``MidpointSanov.binomial_sanov_tail,
      ``MidpointSanov.bernProb_tail_le_exp_dKL,
      ``MidpointSanov.multi_round_sanov_union_bound,
      ``MidpointSanov.depol2Prob_bad_le,
      ``MidpointSanov.thm3_end_to_end_pfail,
      ``MidpointSanov.css_tanner_edge_count_bounds,
      ``MidpointSanov.css_konig_schedule_incidence_compilation,
      ``MidpointSanov.konig_cnot_ancilla_hook_reduced_weight,
      ``MidpointSanov.applyCnotX_fanout_propagation,
      ``MidpointSanov.stage_location_count_le,
      ``MidpointSanov.shifted_data_block_le,
      ``MidpointSanov.stage_split_induction,
      ``MidpointSanov.final_decoding_margin,
      ``MidpointSanov.noisy_readout_margin,
      ``MidpointSanov.stage_split_union_bound,
      ``MidpointSanov.table2_benchmark_w5_v3,
      -- Theorem 4 & Finite Lattice-Animal Enumeration
      ``ShadowPercolation.choose_le_betaFC_pow,
      ``ShadowPercolation.pow_sub_one_div_mono,
      ``ShadowPercolation.single_location_mgf_le,
      ``ShadowPercolation.direct_fault_hypergraph_mgf,
      ``ShadowPercolation.markov_rpow_prodProb_le,
      ``ShadowPercolation.lex_greedy_cover_exists,
      ``ShadowPercolation.stage1_stage2_expectation_factorize,
      ``ShadowPercolation.finite_cluster_percolation_bound,
      ``ShadowPercolation.thm4_pfail_union_bound,
      ``ShadowPercolation.shadow_star,
      ``ShadowPercolation.shadow_bigstar,
      ``ShadowPercolation.greedy_cover_factor_le,
      ``ShadowPercolation.greedy_cover_partition_sum,
      ``ShadowPercolation.exists_shadow_threshold_pos,
      ``ShadowPercolation.geom_tail_sum_le,
      ``LatticeAnimals.bfsExplore_complete,
      ``LatticeAnimals.bfsReconstruct_bfsExplore,
      ``LatticeAnimals.connectedAnimals_card_le_choose,
      ``LatticeAnimals.connectedAnimals_card_le_betaFC_pow,
      ``LatticeAnimals.shadow_graph_percolation_end_to_end,
      ``LatticeAnimals.spacetime_graph_percolation_end_to_end,
      -- Lemma 1
      ``ExactLocality.lem_exact_locality,
      -- Theorem 5
      ``SpacetimePercolation.causal_cone_balance,
      ``SpacetimePercolation.causal_cone_diamond,
      ``SpacetimePercolation.exists_spacetime_threshold_pos,
      ``SpacetimePercolation.block_interleaved_konig_range,
      ``SpacetimePercolation.hgp_hook_syndrome_weight,
      ``SpacetimePercolation.hgp_gint_degree_le,
      ``SpacetimePercolation.telescoping_syndrome_potential,
      ``SpacetimePercolation.telescoping_unit_potential,
      ``SpacetimePercolation.zero_syndrome_leakage,
      ``SpacetimePercolation.r_local_decoder_flip_decoupling,
      ``SpacetimePercolation.thm5_spacetime_pfail_union_bound,
      ``SpacetimePercolation.spacetime_root_cluster_percolation_bound,
      -- Theorem 6 (end-to-end actual HGP(H, H) Abel confinement, w-free noisy SSF & configuration model)
      ``AbelExpanders.cQuadConsec_gt_half,
      ``AbelExpanders.cQuadConsec_le_ratio,
      ``AbelExpanders.cQuadConsec_attained,
      ``AbelExpanders.abel_summation_prefix,
      ``AbelExpanders.abel_summation_repeat_bound,
      ``AbelExpanders.abel_confinement_from_partition,
      ``AbelExpanders.distance_ge_floor_add_one,
      ``AbelExpanders.abel_ssf_intermediate_and_termination,
      ``AbelExpanders.abel_ssf_intermediate_weight,
      ``AbelExpanders.config_model_small_size_bound,
      ``HgpAbelConfinement.prefix_partition_repeat_bound_A,
      ``HgpAbelConfinement.prefix_partition_repeat_bound_B,
      ``HgpAbelConfinement.hgp_abel_linear_confinement,
      ``HgpAbelConfinement.hgp_abel_distance_ge,
      ``HgpAbelSsf.noisyDrop_eq,
      ``HgpAbelSsf.noisyDrop_ge_of_private,
      ``HgpAbelSsf.hgpZSynd_single_generator,
      ``HgpAbelSsf.hgp_abel_noisy_ssf_termination,
      ``ConfigModelExpander.card_perm_mapsTo,
      ``ConfigModelExpander.perm_mapsTo_prob,
      ``ConfigModelExpander.choose_div_choose_le_pow,
      ``ConfigModelExpander.choose_le_exp_hnat,
      ``ConfigModelExpander.exp_hnat_div_le_choose,
      ``ConfigModelExpander.config_model_bad_A_prob_le,
      ``ConfigModelExpander.config_model_linear_size_term_le,
      ``ConfigModelExpander.exists_simple_good_pairing,
      ``ConfigModelExpander.simplePairingToExpander,
      ``ConfigModelLimit.tendsto_union_bound,
      ``ConfigModelLimit.thm6c_expanders_exist,
      -- Theorem 8 (end-to-end FanInCircuit, actual stabilizer depolarizing coupling, chain rule & disjoint volume)
      ``FtqcBarriers.FanInCircuit.lightCone_card_le,
      ``FtqcBarriers.readout_depth_ge_ceil_log,
      ``FtqcBarriers.sum_depolProb_eq_one,
      ``FtqcBarriers.stabilizer_depolarizing_coupling_lower_bound,
      ``FtqcBarriers.chain_rule_any_round_failure,
      ``FtqcBarriers.any_round_survival_distance_and_depth,
      ``FtqcBarriers.disjoint_volume_depth_bound,
      -- Lemma 2
      ``ExpanderConvexity.tendsto_fExp_zero_right,
      ``ExpanderConvexity.tendsto_fExpDeriv_zero_right,
      ``ExpanderConvexity.lem_convexity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholds
