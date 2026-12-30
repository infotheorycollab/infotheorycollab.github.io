import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Hierarchy
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1Barriers
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1BarriersExt
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1BarriersTwoSided
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.HsMixture
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.HsMixtureGeneral
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.ProductSplit
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.ProductSplitLift
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.GaussianProfile
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.LogGrid
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Asymptotics
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.AsymptoticsComplete
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Converses
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.ConversesComplete
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.UnboundedHorizon

/-!
# Tight Bounds, Barriers, and Exact Product Splits for Adaptive Differential Privacy Odometers

Guarded entry module for the complete Lean 4 formalization of
`paper/dp-adaptive-odometer-bounds/main.tex`:

- **Proposition 1 (`prop:hierarchy`)** (`Hierarchy.lean`):
  `d1_implies_d3`, `d3_implies_d2`, `d2_implies_truncatedView`,
  `d2_post_processing`, `d1_iff_d3_pure`.
- **Theorem 1 (`thm:basic-slack`)** (`D1Barriers.lean`, `D1BarriersExt.lean`):
  `basic_slack_d2_zero`, `basic_slack_d1_one_sided_achievability`,
  `basic_slack_d1_one_sided_sharpness`, `basic_slack_d1_two_sided_achievability`,
  `basic_slack_d1_two_sided_sharpness`, `single_round_d1_lower_bound`.
- **Theorem 2 (`thm:branch-domain`)** (`D1Barriers.lean`, `D1BarriersExt.lean`):
  `d1_finite_implies_schedD_le`, `branch_adversary_ineq`, `branch_necessity`,
  `branch_sufficiency_one_sided`.
- **Corollary 1 (`cor:no-smallest`)** (`D1Barriers.lean`, `D1BarriersExt.lean`):
  `no_pointwise_smallest_d1`, `wrrw_one_round_refutation_small_eta`,
  `wrrw_one_round_refutation_fixed_split`.
- **Lemma 1 (`lem:cgf`)** (`HsMixture.lean`):
  `pure_dp_cgf_exp_bound`, `pure_dp_cgf_log_bound`, `psi_le_tanh_sech`, `psi_le_quad`.
- **Theorem 3 (`thm:hs-mixture`)** (`HsMixture.lean`):
  `hs_mixture_optional_stopping`, `hs_conversion_ineq`, `hs_full_attains`,
  `hs_full_d2_valid`, `hs_full_le_hs_disc`, `hs_disc_d2_valid`,
  `hellinger_stopped_lower_bound`, `hellinger_le_cam_tv_bound`,
  `hs_glued_zero_region_d2_valid`.
- **Theorem 4 (`thm:asymptotic`)** (`GaussianProfile.lean`, `LogGrid.lean`, `Asymptotics.lean`):
  `delta_gauss_upper_bound`, `delta_gauss_lower_bound`, `opt_gauss_z_bounds`,
  `asymptotic_opt_ratio`, `asymptotic_kpef_upper`, `asymptotic_d1_d2_separation`.
- **Theorem 5 (`thm:product-split`)** (`ProductSplit.lean`, `ProductSplitLift.lean`):
  `product_split_rr_hs_bound`, `product_split_lower_bound`, `product_split_collapse`,
  `product_split_collapse_sharp_witness`, `product_split_lift_d2`, `product_split_lift_d3`.
- **Theorem 6 (`thm:no-uniform-ratio`)** (`Converses.lean`):
  `opt_le_opt_pdp`, `opt_pdp_chernoff_bound`, `no_uniform_ratio_d1`,
  `two_scale_stopping_ineq`, `no_uniform_ratio_d2`.
- **Theorem 7 (`thm:freezing-kpef`)** (`Converses.lean`):
  `freezing_exceed_prob_eq`, `freezing_bachelier_levy_bound`,
  `kpef_delta_crossing_bound`, `kpef_integral_divergence_subcrit`,
  `kpef_limsup_ge_one`, `kpef_universal_barrier`.
-/

open Lean InfoTheory.PaperProofs.DpAdaptiveOdometerBounds in
run_cmd do
  for result in [
      -- Proposition 1
      ``d1_implies_d3,
      ``d3_implies_d2,
      ``d2_implies_truncatedView,
      ``d2_post_processing,
      ``d1_iff_d3_pure,
      -- Theorem 1
      ``basic_slack_d2_zero,
      ``basic_slack_d1_one_sided_achievability,
      ``basic_slack_d1_one_sided_sharpness,
      ``basic_slack_d1_two_sided_achievability,
      ``basic_slack_d1_two_sided_sharpness,
      ``single_round_d1_lower_bound,
      -- Theorem 2
      ``d1_finite_implies_schedD_le,
      ``branch_adversary_ineq,
      ``branch_necessity,
      ``branch_sufficiency_one_sided,
      ``branch_sufficiency_two_sided,
      -- Corollary 1
      ``no_pointwise_smallest_d1,
      ``no_pointwise_smallest_d1_full,
      ``wrrw_one_round_refutation_small_eta,
      ``wrrw_one_round_refutation_fixed_split,
      -- Lemma 1
      ``pure_dp_cgf_exp_bound,
      ``pure_dp_cgf_log_bound,
      ``psi_le_tanh_sech,
      ``psi_le_quad,
      -- Theorem 3
      ``hs_mixture_optional_stopping,
      ``hs_conversion_ineq,
      ``hs_full_attains,
      ``hs_full_d2_valid,
      ``hs_full_le_hs_disc,
      ``hs_disc_d2_valid,
      ``hs_mixture_general_optional_stopping,
      ``hs_full_general_attains,
      ``hs_full_general_d2_valid,
      ``mixMGeneral_toGeneralMixture,
      ``hellinger_stopped_lower_bound,
      ``hellinger_le_cam_tv_bound,
      ``hs_glued_zero_region_d2_valid,
      -- Theorem 4
      ``delta_gauss_upper_bound,
      ``delta_gauss_lower_bound,
      ``opt_gauss_z_bounds,
      ``asymptotic_opt_ratio,
      ``d2_dominates_opt_pure,
      ``opt_gauss_le_UbarHS,
      ``asymptotic_opt_ratio_two_sided,
      ``asymptotic_kpef_upper,
      ``asymptotic_d1_d2_separation,
      ``d1_smallStepLiminf_tail_bound,
      ``asymptotic_d1_d2_separation_from_d1,
      -- Theorem 5
      ``product_split_rr_hs_bound,
      ``product_split_lower_bound,
      ``product_split_collapse,
      ``product_split_collapse_sharp_witness,
      ``product_split_lift_d2,
      ``product_split_lift_d3,
      -- Theorem 6
      ``opt_le_opt_pdp,
      ``opt_pdp_chernoff_bound,
      ``no_uniform_ratio_d1,
      ``no_uniform_ratio_d1_over_opt,
      ``two_scale_stopping_ineq,
      ``no_uniform_ratio_d2,
      ``no_uniform_ratio_d2_honest,
      -- Theorem 7
      ``freezing_exceed_prob_eq,
      ``freezing_bachelier_levy_bound,
      ``multiScale_freezing_prob_le,
      ``freezing_multiscale_bound,
      ``kpef_delta_crossing_bound,
      ``kpef_integral_divergence_subcrit,
      ``kpef_limsup_ge_one,
      ``kpef_limsup_ge_one_pos,
      ``kpef_universal_barrier,
      ``kpef_universal_barrier_honest,
      -- Unbounded-horizon monotone-convergence lift
      ``d1ValidOneSided_iff_unbounded,
      ``d1ValidTwoSided_iff_unbounded,
      ``d2Valid_iff_unbounded,
      ``d2ValidPure_iff_unbounded
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
