import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.OperationalRisk
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.StaticTesting
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem1_ApproxDP
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem2_PureDP
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem3_ExactSmallM
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.SmallMFeasibility
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Proposition1_GeneralM
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.GeometricPosteriorMean
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem4_StaleSnapshots
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem5_SymmetricSnapshots
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem6_AdditiveNoise
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.AdditivePairPrivacy

/-!
# Continual Age-Dependent Differential Privacy: Count Risk and Snapshot Separations

Guarded partial verification for `paper/continual-age-dependent-dp-tradeoff/main.tex`:

- **Model & Risk Definitions (`Model`):**
  `MarkovChain`, `binaryChain`, `CausalMechanism`, `SatisfiesADP`, `hockeyStick`,
  `IsSingleSnapshot`, `IsFreshOrHold`, `IsSymmetricFreshOrHold`, `D_m`, `D_m_gen`,
  `D_m_stat`, `S_m`, `S_m_fresh`, `S_m_sym_fresh`, `zeroMechanism_satisfiesADP`.
- **Theorem 1 (`thm:approx`):**
  `centralBinom_lt_inv_sqrt`, `centralBinom_le_wallis`, `thm_approx_stat_lb_explicit`,
  `fakeChain_exchangeability_identity`, `fakeChain_histogram_collapse`,
  `thm_approx_universal_ratio`.
- **Theorem 2 (`thm:pure`):**
  `thm_pure_zero_range`, `dyadic_tree_node_sum`, `thm_pure_reset_contraction`,
  `thm_pure_dlap_mobius`, `thm_pure_doeblin_contraction_and_bound`,
  `thm_pure_lazy_binom_ratio`, `thm_pure_lazy_contraction`.
- **Theorem 3 (`thm:exact-m`):**
  `m2_quadrilateral_bound`, `m2W_nonneg`, `m2W_sum_eq_B`, `m2W_sufficiency`, `m2W_stationary`,
  `m3_vertex_reduced_costs`, `m3L_at_prior`, `m3_farkas_dual_slacks_nonneg`,
  `m3_farkas_poly_eq`, `m3_farkas_poly_neg`, `m3_staircase_det_pos`.
- **Proposition 1 (`prop:general-m`):**
  `kmsMatrix_det`, `kmsMatrix_det_pos`, `layerPoly_transpose_eq`,
  `symSuffOpTranspose_inter_eq_zero`, `exists_symSuff_right_inverse`,
  `prop_general_m_positive_perturbation`.
- **Lemma 1 (`lem:slope`), Lemma 2 (`lem:ising-sbp`), Theorem 4 (`thm:stale`):**
  `lem_slope_binary_regression`, `lem_slope_mixture_ratio`,
  `summation_by_parts_ising`, `lem_ising_sbp`,
  `thm_stale_filtered_ising_cov`, `thm_stale_fresh_scaling`,
  `thm_stale_pure_constant_chain`, `thm_stale_approx_constant_chain`.
- **Theorem 5 (`thm:sym`) & Corollary 1 (`cor:sep`):**
  `thm_sym_logOddsPhi_deriv_and_bound`, `symConstC_lt_four`, `mul_exp_neg_le`,
  `thm_sym_scheduled_budget_comparison`, `thm_sym_scheduled_upper_bound`,
  `thm_sym_two_regime_lower_bound`,
  `cor_sep_pure_stale`, `cor_sep_pure_sym`, `cor_sep_approx_stale`.
- **Theorem 6 (`thm:additive`):**
  `thm_additive_ct_nogo`, `thm_additive_discrete_bounded_jump_nogo`,
  `thm_additive_drift_lipschitz`, `thm_additive_ar1_odds_invariant`,
  `thm_additive_ar1_steady_state_risk`.
-/

open Lean InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff in
run_cmd do
  for result in [
      -- Model
      ``zeroMechanism_satisfiesADP,
      ``hockeyStick_nonneg,
      ``hockeyStick_le_iff,
      ``hockeyStick_map_le,
      ``satisfiesADP_iff_hockeyStick,
      ``snapshotKernel_staticDP,
      ``staticRisk_snapshotKernel_eq_stepMSE,
      ``staticInfRisk_le_stepMSE,
      ``staticInfRisk_le_horizonInfRisk,
      ``horizonInfRisk_one_eq_staticInfRisk,
      ``continual_risk_chain,
      ``staticDP_along_updates,
      ``thm_approx_stat_one_bit,
      -- Theorem 1
      ``centralBinom_lt_inv_sqrt,
      ``centralBinom_le_wallis,
      ``thm_approx_stat_lb_explicit,
      ``fakeChain_exchangeability_identity,
      ``fakeChain_histogram_collapse,
      ``thm_approx_universal_ratio,
      -- Theorem 2
      ``thm_pure_zero_range,
      ``dyadic_tree_node_sum,
      ``thm_pure_reset_contraction,
      ``thm_pure_dlap_mobius,
      ``thm_pure_doeblin_contraction_and_bound,
      ``thm_pure_lazy_binom_ratio,
      ``thm_pure_lazy_contraction,
      -- Theorem 3
      ``m2_quadrilateral_bound,
      ``m2W_nonneg,
      ``m2W_sum_eq_B,
      ``m2W_sufficiency,
      ``m2W_stationary,
      ``m3_vertex_reduced_costs,
      ``m3L_at_prior,
      ``m3_farkas_dual_slacks_nonneg,
      ``m3_farkas_poly_eq,
      ``m3_farkas_poly_neg,
      ``m3_dual_correction_vanishes,
      ``m3_no_sufficient_block,
      ``m3_staircase_det_pos,
      -- Proposition 1
      ``kmsMatrix_det,
      ``kmsMatrix_det_pos,
      ``layerPoly_transpose_eq,
      ``symSuffOpTranspose_inter_eq_zero,
      ``exists_symSuff_right_inverse,
      ``prop_general_m_positive_perturbation,
      ``geomPosteriorMean_strictMono,
      -- Lemma 1, Lemma 2, Theorem 4
      ``lem_slope_binary_regression,
      ``lem_slope_mixture_ratio,
      ``summation_by_parts_ising,
      ``lem_ising_sbp,
      ``thm_stale_filtered_ising_cov,
      ``thm_stale_fresh_scaling,
      ``thm_stale_pure_constant_chain,
      ``thm_stale_approx_constant_chain,
      -- Theorem 5 & Corollary 1
      ``thm_sym_logOddsPhi_deriv_and_bound,
      ``symConstC_lt_four,
      ``mul_exp_neg_le,
      ``thm_sym_scheduled_budget_comparison,
      ``thm_sym_scheduled_upper_bound,
      ``thm_sym_two_regime_lower_bound,
      ``cor_sep_pure_stale,
      ``cor_sep_pure_sym,
      ``cor_sep_approx_stale,
      -- Theorem 6
      ``thm_additive_ct_nogo,
      ``thm_additive_discrete_bounded_jump_nogo,
      ``thm_discrete_additive_pair_not_private,
      ``thm_additive_drift_lipschitz,
      ``thm_additive_drift_of_odds_invariant,
      ``thm_additive_ar1_odds_invariant,
      ``thm_additive_ar1_steady_state_risk] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
