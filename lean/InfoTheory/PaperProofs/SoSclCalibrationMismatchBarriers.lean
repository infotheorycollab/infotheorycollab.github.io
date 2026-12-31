import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.GexitBitwiseKL
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.TreeAveraging
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BecHalfBarrier
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.MismatchL1
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Steering
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.SubtreeClimb
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PolarQuantiles
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BitwiseProduct
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Coarse
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.StoppedTrace
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Transitions
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Score
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Truncated
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.StoppedKL
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ProductBits
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Memoryless
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Trace
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Posterior
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Coordinate
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Subtree
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PolarDual
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ListConverse
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ParityFamily
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ReleasedSuffix
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.DynamicFrozenLaws
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PrefixFibers
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.FixedRate
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.LabelDivergence

/-! Complete Lean 4 formalization entry point for
`so-scl-calibration-mismatch-barriers` covering Theorems 1–8,
Propositions 1–3, Lemma 1, and Corollary 1. External literature inputs
(Shevtsova's iid Berry–Esseen bound, Arıkan–Telatar fast polarization,
Hassani–Alishahi–Urbanke / Mondelli–Hassani–Urbanke scaling envelopes,
and the GEXIT Area Theorem) are parameterized as explicit hypotheses
rather than axioms. All declarations are audited below against the
standard Lean axiom set `[propext, Classical.choice, Quot.sound]`. -/

open InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open Lean in
run_cmd do
  for n in #[``Mass.bias, ``Mass.slack, ``Mass.bounds, ``Mass.md, ``expected,
      ``Mass.slack_density, ``Densities.weighted_com, ``Densities.bias, ``Densities.exact_md,
      ``Densities.md, ``Densities.mse, ``Densities.W_strict, ``pointwise_obstruction,
      ``Decoder.symmetry, ``Decoder.partition, ``Decoder.support, ``Decoder.estimator_pos,
      ``Decoder.mse, ``Decoder.strict, ``Dynamic.pivot, ``Dynamic.wrong_prefix,
      ``Dynamic.crc, ``Dynamic.sc_shift, ``Dynamic.coupledOfChannel, ``Dynamic.Coupled.invariant,
      ``Dynamic.Coupled.invariant_law, ``Prefix.Code.fill_injective, ``Prefix.Code.sc_sum,
      ``Prefix.Code.discounted, ``Prefix.Code.history, ``Prefix.Code.pruned_sum, ``Prefix.Code.prune_symmetry,
      ``discard_comparison, ``Densities.confidence, ``Densities.rejection, ``fast_tail, ``transfer,
      ``BEC.complement, ``BEC.sensitivity, ``BEC.dual_ratio, ``BEC.dual_linear, ``BEC.no_half,
      ``Decoder.mse_kl, ``Decoder.dominates, ``Mass.pinsker, ``binary_pinsker, ``log_sum,
      ``Parity.exact_iff, ``Parity.bsc_exact, ``Parity.erasure_total, ``Parity.erasure_valid,
      ``Parity.unequal_pairs, ``ListBound.converse, ``ListBound.competitors,
      ``ListBound.overlap_integrable, ``ListBound.renyi,
      ``Tree.bias, ``Tree.select, ``Tree.iterate, ``Polar.duality, ``Polar.rev_good,
      ``Polar.pairing, ``Polar.orthogonal, ``Polar.involution, ``Polar.flip_code,
      ``Polar.self_dual, ``Polar.extrinsic, ``Polar.quarter, ``Polar.unknown_mono,
      ``Polar.bit_posterior, ``Polar.entropy_half, ``Polar.entropy_le, ``Polar.bitwise,
      ``Prefix.Code.scl, ``Prefix.Code.survivor_iff, ``Prefix.Code.pruned_mass,
      ``Prefix.Code.winner_max, ``Prefix.Code.cut_possible,
      ``Prefix.Code.Binary.probability, ``Prefix.Code.Binary.released_probability,
      ``Prefix.Code.Binary.released_density, ``Prefix.Code.Binary.weighted,
      ``Prefix.Code.Binary.exact_bias, ``Prefix.Code.Binary.exact_misdetection,
      ``Bits.product_kl, ``Bits.mix, ``Bits.pointwise, ``Bits.average, ``Prefix.Code.Binary.ref_size,
      ``Dispersion.dispersion, ``Dispersion.floor, ``Dispersion.erasure,
      ``Frontier.labels, ``Frontier.Suffix.chain, ``Frontier.Suffix.paid_nonneg,
      ``Frontier.exchange, ``Cdf.standardized, ``Cdf.truncated, ``Cdf.mean_pair, ``Cdf.square_pair,
      ``Cdf.moments, ``Cdf.tail_lower,
      ``Prefix.Code.Binary.score_law, ``Prefix.Code.Binary.noise_product,
      ``Prefix.Code.Binary.meta_converse, ``Prefix.Code.Binary.list_lower,
      ``Prefix.Code.disc_score, ``Prefix.Code.tm_tags, ``Prefix.Code.info_transition,
      ``Prefix.Code.frozen_transition, ``Prefix.Code.tags_sum,
      ``Prefix.Code.frozen_node, ``Prefix.Code.info_node, ``Prefix.Code.fine_kl,
      ``Prefix.Code.coarse_fine, ``Prefix.Code.mse_stopped,
      ``Decoder.coarse_bound, ``Bits.risk_bounds,
      ``Prefix.Code.Binary.bitwise_kl_bound,
      ``Quantiles.bsc_check_taylor, ``Quantiles.lyap_lower, ``Quantiles.lyap_upper,
      ``Quantiles.quantile_bounds,
      ``Steering.BmsModel.v_minus_bounds, ``Steering.BmsModel.reach_window,
      ``Steering.BmsModel.trim_round, ``Steering.BmsModel.final_pe_adjust,
      ``Steering.BmsModel.outer_steering_loop, ``Steering.BmsModel.telescoping_step_bound,
      ``Steering.BmsModel.discharge_adjust_hypotheses,
      ``Steering.etaBEC_bounds, ``Steering.column_weight_eq, ``Steering.bec_check_tail_landing,
      ``Steering.bec_steer_one_round, ``Steering.bec_steer_loop,
      ``SubtreeClimb.Xi_sub, ``SubtreeClimb.list_fano_bits, ``SubtreeClimb.renyi_sufficient,
      ``SubtreeClimb.dispersion_converse_limit, ``SubtreeClimb.subtree_climb_fano,
      ``SubtreeClimb.avg_list_fano_bits, ``SubtreeClimb.bsc_dispersion_zscore_limit,
      ``MismatchL1.check_bhatt_pointwise, ``MismatchL1.plus_pe_upper_pointwise,
      ``MismatchL1.plus_pe_lower_of_cs, ``MismatchL1.plus_pe_lower_from_integral,
      ``MismatchL1.conv_le_two_max, ``MismatchL1.rep4_scale_16, ``MismatchL1.max_tuple_le_sum,
      ``MismatchL1.rep4_check_pointwise, ``MismatchL1.bsc_check_tail_sensitivity,
      ``MismatchL1.l1_failure_bsc, ``MismatchL1.l1_failure_bec, ``MismatchL1.bsc_steered_error_lower,
      ``BecHalfBarrier.complement_subtree_select, ``BecHalfBarrier.dual_sensitivity_both,
      ``BecHalfBarrier.branch_max_drift, ``BecHalfBarrier.list_miss_of_dim,
      ``BecHalfBarrier.moment_explosion_of_tail, ``BecHalfBarrier.matched_design_contrast,
      ``BecHalfBarrier.kronecker_column_decouple, ``BecHalfBarrier.rank_nullity_dim_lower,
      ``BecHalfBarrier.binomial_tail_lower, ``BecHalfBarrier.bec_half_liminf_half,
      ``TreeAveraging.bhatt_var_ge_half_ent_var, ``TreeAveraging.feasible_self_contained_278,
      ``TreeAveraging.feasible_bsc_327, ``TreeAveraging.feasible_bec_355,
      ``TreeAveraging.eventually_margin_of_exponents,
      ``TreeAveraging.check_entropy_subadd, ``TreeAveraging.bsc_check_entropy_sensitivity,
      ``TreeAveraging.perturbed_envelope_contraction, ``TreeAveraging.tree_averaging_liminf_half,
      ``TreeAveraging.bernoulli_coupling_entropy_drop,
      ``GexitBitwiseKL.gexit_direct_bound, ``GexitBitwiseKL.gexit_bsc_kernel_ge,
      ``GexitBitwiseKL.partition_entropy_bound, ``GexitBitwiseKL.partition_entropy_sum,
      ``GexitBitwiseKL.bit_map_tendsto_zero, ``GexitBitwiseKL.phiBsc_one,
      ``GexitBitwiseKL.bec_logloss_pointwise, ``GexitBitwiseKL.bsc_combined_pointwise,
      ``GexitBitwiseKL.cov_bound_of_var, ``GexitBitwiseKL.bsc_logloss_pointwise,
      ``GexitBitwiseKL.bec_half_kl_positive, ``GexitBitwiseKL.sqrt_one_sub_sq_strict_concave,
      ``GexitBitwiseKL.strict_jensen_finite, ``GexitBitwiseKL.two_stage_decay_ratios,
      ``GexitBitwiseKL.monomial_shift_expansion, ``GexitBitwiseKL.pointwise_bec_survival] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
