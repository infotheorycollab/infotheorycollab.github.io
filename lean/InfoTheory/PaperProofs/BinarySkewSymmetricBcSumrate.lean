import InfoTheory.PaperProofs.BsscRtdMartonPoint
import InfoTheory.PaperProofs.BsscSumRateWindow
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CoopAndMartonAlgebraic
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.SlopeObstruction
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BlackwellConvexity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowConverse
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowAttainment
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowSymmetry
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAndLocal
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaFinalComparisons
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.TwoLetterKktLocal
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.KrawczykRoot
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.MergeBarrier
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartCover
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationHessian
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBranchMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContactCover
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationMarginalRate
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationProductFace
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBsscActive
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationConeChart
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationTheorem

/-!
# Lean 4 Verification Entry Module for `binary-skew-symmetric-bc-sumrate`

Aggregates and axiom-audits all analytical theorems and reductions for the preprint
*Auxiliary-Receiver Infima, Multi-Letter Tensorization Barriers, and Certified Sum-Rate Bounds
for the Binary Skew-Symmetric Broadcast Channel*:

- **Proposition 1 (`prop:coop`):** `BsscSumRateWindow.bcCapacityRegion_subset_sum_le`,
  `BsscSumRateWindow.bssc_joint_mutualInfo`, `BsscSumRateWindow.bssc_joint_capacity`,
  `BsscSumRateWindow.bsscSumCapacity_le_half`, `bssc_coupling_unique`,
  `bssc_satoOuterBound_eq_half`.
- **Proposition 2 (`prop:marton_algebraic`):** `D_a_unique_max`, `q_a_half_eq`,
  `bssc_rtd_formula`, `martonSumRate_skewSymZChannel`, plus the rational RTD bounds
  in `BsscRtdMartonPoint` and `BsscSumRateWindow`.
- **Theorem 1 (`thm:blackwell_convexity`):** `BlackwellMeasure.integral_one`,
  `blackwell_converse_realization`, `blackwellMI_dmcToBlackwellMeasure`,
  `blackwellMI_mix`, `funcFGKlam_convex`, `funcFJ_convex`, `phi_k_prodAtom`,
  `kLetterMultiplier_prodAtom`, `kLetterMultiplier_sum`, `kLetter_kkt_delta_lower_bound`.
- **Theorem 2 (`thm:flow_converse`):** `flow_converse_finite_channels`,
  `bcSumCapacity_le_finiteFGKLam`, `finiteChannelFlowObjective_isGreatest`,
  `finiteFGKLam_isGreatest`, and `finiteFGKLam_skew_mirror_uniform`.
- **Corollary 1 (`cor:multihop`):** `multihop_subadditivity_obstruction`.
- **Theorem 3 (`thm:exact_infima`):** `bssc_FJ_exact_infimum`, `bssc_FGK_zero_exact_infimum`,
  `bssc_FGK_tilted_exact_infimum`, `bssc_exact_strict_separation`,
  `bssc_reported_values_strictly_below_exact_infima`, `geng_published_value_lower`,
  and `gln_published_value_lower`.
- **Proposition 3 (`prop:gn_thm8`, analytic reductions):** `gn_thm8_lambda_avg`,
  `gn_thm8_concavity_identity` (paired with `verify_bssc_sumrate.py`).
- **Proposition 4 (`prop:2letter_local`, analytic reductions):** `loewner_hessian_lower_bound`,
  `strong_convexity_cert_nonneg`, `not_convex_of_neg_second_deriv` (paired with
  `verify_bssc_sumrate.py`).
- **Theorem 4 (`thm:merge_barrier`):** `bssc_avg_output_entropy_le`, `bssc_dual_branch_eval`,
  `column_merge_lemma`, `singularity_free_entropy_identity`, `convex_concave_barrier_ineq`,
  `projectiveCone_convex` (paired with `verify_bssc_sumrate.py` for 4096-to-179 enumeration
  and local concavity).
- **Theorem 5 (`thm:stability`):** `bssc_marton_perturbation_stability` proves both parts from
  the strict center certificate and the cited Marton results. The support modules establish
  the active-face and barrier estimates, their transfer to the marginal-channel topology,
  and the two-point RTD and weight-minimization arguments.
- **Theorem 6 (`thm:slope_obstruction`):** `supergrad_slope_bound`,
  `nonvanishing_shaping_weight`, `skew_symmetric_midpoint_optimal`,
  `fixedInputMartonM_skew_symm`.
-/

run_cmd do
  for result in [
      -- Proposition 1
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bcCapacityRegion_subset_sum_le,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bssc_joint_mutualInfo,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bssc_joint_capacity,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bsscSumCapacity_le_half,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_coupling_unique,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_satoOuterBound_eq_half,
      -- Proposition 2
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.D_a_unique_max,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.q_a_half_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_rtd_formula,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonSumRate_skewSymZChannel,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.analyticOn_skewSymZChannel_martonSumRate,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonSumRate_skewSymZChannel_with_rtd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_martonSumRate_eq_rtd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_rtd_fifth_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_rtd_three_nineteenths_eq,
      -- Theorem 1
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.BlackwellMeasure.integral_one,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_converse_realization,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwellMI_dmcToBlackwellMeasure,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwellMI_mix,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFJ_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phi_k_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kLetterMultiplier_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kLetterMultiplier_sum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kLetter_kkt_delta_lower_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_bcPower_symmetrize_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_bcPower_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_chord_minorants,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_multiplier_law,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_infima,
      -- Theorem 2 & Corollary 1
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.seqTotalCorr_nonneg,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.csiszar_sum_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hybrid_totalCorr_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_algebraic_master,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_le_uniform_of_skew_mirror,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.multihop_subadditivity_obstruction,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_converse_finite_channels,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcSumCapacity_le_finiteFGKLam,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteChannelFlowObjective_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteFGKLam_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteFGKLam_skew_mirror_uniform,
      -- Theorem 3 & Propositions 3-4 analytic reductions
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.piecewiseMajorant_concave_and_ge,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_binaryL,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.double_tangent_of_stationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binary_support_uniqueness_M1,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binary_weights_unique,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gn_thm8_lambda_avg,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gn_thm8_concavity_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.loewner_hessian_lower_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.strong_convexity_cert_nonneg,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.not_convex_of_neg_second_deriv,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_krawczyk_root_of_interval_bounds,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_mirror_local_converse_of_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_single_local_converse_of_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.sylvester_three_nonneg,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FJ_exact_infimum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_zero_exact_infimum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_tilted_exact_infimum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_exact_strict_separation,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_reported_values_strictly_below_exact_infima,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.geng_published_value_lower,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gln_published_value_lower,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gn_thm8_outer_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_skew_genie,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_gnThm8Value,
      -- Theorem 4
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_avg_output_entropy_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual_branch_eval,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.column_merge_lemma,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singularity_free_entropy_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.convex_concave_barrier_ineq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.projectiveCone_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_canonical_chart_maximum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_barrier_printed,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_projectiveCone_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nletter_onepoint_dual_criterion,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_twoUse_eq_of_dual,
      -- Theorem 5
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hessian_rank1_operator_norm_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_alpha_half_deriv_pos,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.marton_prod_of_local_phi_additivity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.marton_self_prod_eq_two_mul,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.marton_prod_of_local_phi_upper,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.compact_strict_gap_persists,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.compact_unique_minimizer_localizes,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concave_tilt_slopes_at_max,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concaveEnv_tilt_sup_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.entropy_hessian_row_tendsto_zero,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_bcProd_superadd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_deterministicChartValue,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_dualFuncB_of_agn,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_attained_on_canonicalChart,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_binary_tilt_of_support,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_deriv_entropyRow_at_fullSupport,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_entropy_row_hessian,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.active_face_line_le_of_stationary_and_neg_curvature,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonPhi_bcProd_le_of_tilts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncB_bcProd_eq_of_chart_cover,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_martonPhi_of_agn,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_martonPhi_half_unique_min,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonPhi_binary_supporting_tilt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_binary_supporting_tilt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_product_on_smaller_neighborhood,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_two_branch_prior_unique,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_branchChart_maximizer_localizes,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marginal_neighborhood_inside_rows,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_product_on_smaller_marginal_neighborhood,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_at_indep,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncB_bcProd_eq_of_center_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_stationary,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.deriv_deriv_deterministic_dual_line,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_deterministicDualQuadratic,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncG_product_active_face,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.BsscProductEncoding.objective_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_bsscProductBranchValue_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.weightedBarrierSlope_half_zero,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_le_weightedBarrier,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncG_strict_barrier_on_compact,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.isOpen_barrierChart,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrierChart_decompose,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_perturbation_stability,
      -- Theorem 6
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.supergrad_slope_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nonvanishing_shaping_weight,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.skew_symmetric_midpoint_optimal,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMarton_bounds,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonL_concave,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonM_concave,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMarton_supergrad_slope_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonL_receiverRevealedMix_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nonvanishing_shaping_weight_infDist,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonTwoLetterGain_of_skew_symmetric_midpoint,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fixedInputMartonM_skew_symm] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
