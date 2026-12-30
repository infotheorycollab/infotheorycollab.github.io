import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Defs
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.BlockGrouping
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Midpoint
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Reduction
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.DiscreteGaussian
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.EntropicChang
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TwoSummand
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.HybridMonotonicity
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.SubgroupTransfer
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.AllOrder
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.DiscreteGaussianEntropy
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.EntropicChangCoupling
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryPhaseLimit
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryNormalCLT
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.HybridRegularity

/-!
# Discrete Entropy Power Inequalities via Subgroups and All-Order Entropy Increments

Entry module and standard-axiom guard for the Lean 4 formalization of every numbered
lemma, proposition, and theorem in `discrete-epi-subgroups-orders`:

* **Lemma 1** (`Reduction.lean`):
  - `freeAbelian_injective_hom`, `freeAbelian_projection_preserves_entropy` (finitely supported reduction to `ℤ`)
  - `countable_truncation_tendsto` (countable finite-entropy truncation)
* **Lemma 2** (`Midpoint.lean`):
  - `four_mul_rectangleTrapezoidIntegral_eq`, `rectangle_peeling_midpoint`, `lchain_peeling_card_le`
* **Lemma 3** (`BlockGrouping.lean`):
  - `block_grouping_all_order` (block grouping from fixed-order to all-order `O(1/n)`)
* **Proposition 1** (`HybridMonotonicity.lean`, `HybridRegularity.lean`):
  - `abbn_variance_drop`, `hybrid_fisher_mono`, `hybrid_entropy_monotonicity`
  - `hybrid_entropy_monotonicity_boundedCompact`, with the joint-density entropy formula
    and regularity for every positive convolution power
* **Theorem 1** (`TwoSummand.lean`):
  - `peak_two_summand_epi`, `two_summand_epi_int_fin`, `two_summand_discrete_epi`, `two_summand_discrete_epi_explicit`
* **Theorem 2** (`TreeCarry.lean`):
  - `tree_channel_mi_le`, `tree_channel_mi_eq_attained`, `carryJitterOverhead_le_cpe`, `cpe_irwinHall_le`
  - `carryWindowProfile_eq_uniform_carryJitterOverhead`, `carryWindowProfile_saturates`,
    `carryJitterLengthInterpolation_concave`, `carryJitterPsi_isGreatest`, `carryJitterPsi_attained`,
    `carryJitterPsi_small_shift`, `cpe_irwinHall_carry_limit` in the carry support modules
* **Theorem 3** (`SubgroupTransfer.lean`):
  - `dobrushin_kl_contraction_fin`, `carryDiff_eq_phaseMI_finSupp`, `carryDiff_nonneg_finSupp`,
    `carryDiff_antitone_finSupp`, `carryDiff_le_min_finSupp`, `carryDiff_le_multiShiftTV_mul_irwinHallDiff`,
    `irwinHallDiffEntropy_diff_antitone`, `irwinHallDiffEntropy_diff_one`, `irwinHallDiffEntropy_diff_lt_two_div`,
    `cell_identity`, `single_shift_subgroup_transfer_finSupp`, `single_shift_subgroup_transfer`,
    `multi_shift_subgroup_transfer_finSupp`, `multi_shift_subgroup_transfer`
  - `carryDiff_eq_phaseMI`, `carryDiff_nonneg_and_antitone`, `carryDiff_le_min` for arbitrary integer noise
* **Theorem 4** (`EntropicChang.lean`):
  - `entropic_chang_dim_le`, `entropic_chang_approx_period`, `entropic_chang_sharpness_with_kl`
* **Theorem 5** (`AllOrder.lean`):
  - `approx_period_of_inverse_hypotheses` (conditional on explicit `InverseAdditiveHypotheses`, zero custom axioms)
* **Theorem 6** (`AllOrder.lean`):
  - `all_order_discrete_epi_of_inverse_hypotheses` (conditional on explicit `InverseAdditiveHypotheses`, zero custom axioms)
* **Theorem 7** (`DiscreteGaussian.lean`, `DiscreteGaussianEntropy.lean`):
  - `discreteGaussian_centered_exact`, `discreteGaussian_halfShifted_exact`, `centeredDG_entropy_ge_log`,
    `discreteGaussian_necessity_of_epsilon`, `dgWeight_asymptotic`, `discreteGaussian_deficit_asymptotic`
  - `centeredDG_entropy_asymptotic`, `centeredDG_deficit_entropy_asymptotic`
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrders

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

-- Verify that every exported theorem depends only on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
run_cmd do
  for result in #[
      -- Core convolution & entropy monotonicity
      ``GroupPMF.hasFiniteEntropy_conv_and_le,
      ``GroupPMF.entropy_conv_ge_left,
      ``GroupPMF.entropy_conv_submodular,
      ``GroupPMF.deltaSeq_antitone,
      -- Lemma 1 (Reduction to finite support on ℤ)
      ``freeAbelian_injective_hom,
      ``freeAbelian_projection_preserves_entropy,
      ``countable_truncation_tendsto,
      -- Lemma 2 (Midpoint rectangle peeling)
      ``four_mul_rectangleTrapezoidIntegral_eq,
      ``rectangle_peeling_midpoint,
      ``lchain_peeling_card_le,
      -- Lemma 3 (Block grouping)
      ``block_grouping_all_order,
      -- Proposition 1 (Hybrid monotonicity)
      ``abbn_variance_drop,
      ``hybrid_fisher_mono,
      ``hybrid_entropy_monotonicity,
      ``boundedCompactPdf_iff_compact_support,
      ``HybridLaw.convPow_isRegular_of_boundedCompact,
      ``HybridLaw.map_sum_toMeasure,
      ``HybridLaw.mixedEntropy_eq_jointPdf,
      ``hybrid_entropy_monotonicity_boundedCompact,
      -- Theorem 1 (Two-summand discrete EPI)
      ``peak_two_summand_epi,
      ``two_summand_epi_int_fin,
      ``two_summand_discrete_epi,
      ``two_summand_discrete_epi_explicit,
      ``min_exp_bounds_le_geom,
      -- Theorem 2 (Tree-structured carry channel)
      ``tree_channel_mi_le,
      ``tree_channel_mi_eq_attained,
      ``carryJitterOverhead_le_cpe,
      ``cpe_irwinHall_le,
      ``carryJitterOverhead_cpe_bounds,
      ``hasLaw_sum_uniform_irwinHall,
      ``irwinHallLaw_Iic,
      ``carryWindowProfile_zero,
      ``carryWindowProfile_eq_uniform_carryJitterOverhead,
      ``carryWindowProfile_saturates,
      ``carryJitterLengthInterpolation_concave,
      ``carryJitterPsi_attained,
      ``carryJitterOverhead_le_psi,
      ``carryJitterPsi_isGreatest,
      ``carryJitterPsi_eq_sSup,
      ``carryJitterPsi_small_shift,
      ``cpe_irwinHall_carry_limit,
      -- Theorem 3 (Subgroup transfer & carry-jitter bounds)
      ``dobrushin_kl_contraction_fin,
      ``carryDiff_eq_phaseMI_finSupp,
      ``carryDiff_nonneg_finSupp,
      ``carryDiff_antitone_finSupp,
      ``carryDiff_le_min_finSupp,
      ``carryDiff_eq_phaseMI,
      ``carryDiff_nonneg_and_antitone,
      ``carryDiff_le_min,
      ``carryDiff_le_multiShiftTV_mul_irwinHallDiff,
      ``irwinHallDiffEntropy_diff_antitone,
      ``irwinHallDiffEntropy_diff_one,
      ``irwinHallDiffEntropy_diff_lt_two_div,
      ``cell_identity,
      ``single_shift_subgroup_transfer_finSupp,
      ``single_shift_subgroup_transfer,
      ``multi_shift_subgroup_transfer_finSupp,
      ``multi_shift_subgroup_transfer,
      -- Theorem 4 (Entropic Chang & approximate period)
      ``entropic_chang_dim_le,
      ``entropic_chang_approx_period,
      ``entropic_chang_sharpness,
      ``klDivGroup_deterministic_graph,
      ``torusNorm_grid_separation,
      ``entropic_chang_sharpness_with_kl,
      -- Theorem 5 & Theorem 6 (Single-exponential approximate period & all-order EPI)
      ``approx_period_of_inverse_hypotheses,
      ``all_order_discrete_epi_of_inverse_hypotheses,
      -- Theorem 7 (Discrete Gaussian exactness & necessity of ε)
      ``theta3_poisson,
      ``theta2_poisson,
      ``theta2_lt_theta3,
      ``dgWeight_gt_half,
      ``dgWeight_lt_one,
      ``discreteGaussian_centered_exact,
      ``discreteGaussian_halfShifted_exact,
      ``centeredDG_entropy_ge_log,
      ``discreteGaussian_necessity_of_epsilon,
      ``dgWeight_asymptotic,
      ``discreteGaussian_deficit_asymptotic,
      ``centeredDG_entropy_asymptotic,
      ``centeredDG_deficit_entropy_scale,
      ``centeredDG_deficit_entropy_asymptotic] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrders
