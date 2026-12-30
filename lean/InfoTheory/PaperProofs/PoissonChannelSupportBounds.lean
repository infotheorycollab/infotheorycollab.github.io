/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CellAndLikelihood
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointCriterion
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointMain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointBorel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitary
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetDigamma
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitaryMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompression
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionMain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionConsequences
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthCore
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthJensen
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep1
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep3
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthLowCap
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthManuscript
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaExpectation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvolutionKernel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinSaddleBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeAndBifurcation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundParseval
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.EntireGapSecondDeriv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinAsymptotics
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinDensityFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkFlatness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkFlatnessFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkMain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessAndLowerBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessRatios
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessEnergy
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessHermite
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessPerturb
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessMain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessFractional
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundCore
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundDeconv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvAtomBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundAndTradeoff
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Theorem3AndCor1Const
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Corollary2Full
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeUniqueness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTransversality
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.PeakLayerEnv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCommutator
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.PeakLocalLimit
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCompactness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineExistence
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCm
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineManuscript
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSupportTransfer
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTransitionTheorem

/-!
# Paper Proofs: Near-Optimal Discrete Inputs for the Peak-Limited Poisson Channel

Umbrella module re-exporting all kernel-verified Lean 4 theorems backing
`paper/poisson-channel-support-bounds/main.tex` (using the current numbering:
Lemmas 1–4, Propositions 1–2, Theorems 1–7, Corollaries 1–2). See the
Paper-to-Lean Verification Map in `paper/poisson-channel-support-bounds/REVIEW.md`
for the exact correspondence between manuscript statements, Lean declarations,
and cited external inputs (`CitedInputs.lean`: `ShamaiOptimizer`, `LapidothMoserInput`,
`DigammaInfDivInput`).

* **Lemma 1** (`CellAndLikelihood`):
  `rootCellMass_rescaled_le_exp_one`, `poissonPmf_le_diag_exp`, `diag_exp_le_poissonPmf`,
  `rescaledOutput_le_envelope`.
* **Theorem 1** (`InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak`):
  `eventually_optimizer_support_gt`.
* **Lemma 2** (`DigammaMeasure`, `DigammaExpectation`, `DigammaBulkFlatness`,
  `DigammaBulkBounds`, `DigammaBulkFlatnessFull`, `DigammaBulkAssembly`, `DigammaBulkMain`):
  `digammaMeasure_poisson_integral`, `digammaMeasure_unitCell_le`,
  `lemma2_part2_digamma_KL`, `lemma2_part2_digamma_KL_zero`,
  `lemma2_part3_discrete_lipschitz_upgrade`, `lemma2_part3_full`.
* **Lemma 3** (`GramUnitary`, `BinetDigamma`, `BinetIntegral`, `GramUnitaryMeasure`):
  `weightedPoissonSignedOp_inner_eq_evenGaussConvSigned`, `weightedPoissonSignedOp_l2_eq_plancherel`,
  `binet_digamma_nat`, `binet_log_gamma_half_nat`,
  `centralBinomWeight_mul_digammaWeight_lt_c₀`, `centralBinomWeight_mul_digammaWeight_asymptotic`.
* **Lemma 4** (`MellinSaddleBounds`, `MellinAsymptotics`, `MellinDensityFull`):
  `complex_binet_digamma_bound`, `mellinRhoRoot_bdd_and_tendsto`, `lemma4_digamma_density_full`.
* **Theorem 2** (`DeconvolutionKernel`, `ExpFlatnessAndLowerBound`, `ExpFlatnessRatios`,
  `ExpFlatnessNorms`, `ExpFlatnessEnergy`, `ExpFlatnessKKT`, `ExpFlatnessHermite`,
  `ExpFlatnessPerturb`, `ExpFlatnessMain`):
  `gamma_weight_poisson_conjugation`, `theorem2_quadratic_energy_closing`,
  `theorem2_count_flatness_from_weighted_l2`, `theorem2_exp_flatness_full`,
  `theorem2_exp_flatness_fractional`.
* **Theorem 3** (`LowerBoundCore`, `LowerBoundDeconv`, `DeconvAtomBound`, `Theorem3AndCor1Const`):
  `deconv_atom_mass_bound`, `middle_half_mass_lower_bound`, `subinterval_mass_lower_bound`,
  `theorem3ConstInf_pos`, `theorem3ConstBeta_pos`, `theorem3_a23_lower_full`,
  `theorem3_exact_lower_full`.
* **Proposition 1** (`MomentCompression`, `MomentCompressionMain`,
  `MomentCompressionAssembly`, `MomentCompressionConsequences`):
  `proposition1_moment_compression`, `proposition1_eps_capacity_support_bound`,
  `minSupportEps_le_universal`, `minSupportEps_tradeoff_upper`,
  `minSupportEps_stretched_exp_upper`.
* **Corollary 1** (`LowerBoundAndTradeoff`, `Theorem3AndCor1Const`):
  `corollary1_tradeoff_full`, `cor1_const_gt_0116`, `corollary1_intermediate_liminf_full`.
* **Theorem 4** (`GaussianEdgeAndBifurcation`, `GaussianEdgeUniqueness`, `GaussianEdgeFull`,
  `PeakLayerEnv`, `HalfLineCommutator`, `PeakLocalLimit`, `HalfLineCompactness`, `HalfLineExistence`,
  `HalfLineManuscript`):
  `halfline_F_neg_one_gt_half`, `halfline_atom_zero_lt_one`, `bilateral_laplace_uniqueness`,
  `halfline_kkt_uniqueness`, `halfline_kkt_uniqueness_unconditional`, `halfline_F_deriv_neg`,
  `halfline_F_unbounded_support`, `theorem4_peak_layer_jensen_count`,
  `peakAnalyticGap_neg_one_ge_quarter`, `theorem4_edge_limit_complete`,
  `theorem4_halfline_gaussian_kkt`, `theorem4_poisson_edge_convergence`,
  `theorem4_awgn_edge_convergence_full`, `theorem4_common_peak_layer_count`.
* **Proposition 2** (`TwoPointCriterion`, `TwoPointOptimality`, `TwoPointMain`, `TwoPointFull`):
  `twoPointGamma_nonneg_of_le_two_sqrt`, `twoPoint_optimality_and_gap`,
  `exists_binary_kkt_maximizer`, `proposition2_two_point_full`.
* **Theorem 5** (`GaussianEdgeAndBifurcation`, `BoundedWidthTransversality`, `BoundedWidthFull`,
  `BoundedWidthCm`, `BoundedWidthExpansion`, `BoundedWidthSupportTransfer`,
  `BoundedWidthGaussianThreshold`):
  `poissonLLRFirstOrder_odd`, `theorem7_odd_contrast_cancellation`,
  `poissonStdLLR_expansion_error`, `theorem7_amplitude_threshold_expansion`,
  `stein_pairing_odd_sech_sq_pos`, `transverse_zero_rate`, `bifurcation_quadratic_gain`,
  `theorem5_support_transfer_full`, `theorem5_threshold_expansion_full`,
  `complex_poisson_local_limit`, `poissonCenteredKKTC_tendsto_uniform`,
  `poissonCenteredKKT_Cm_tendsto`, `awgn_kkt_uniqueness`, `centeredPrior_tendsto_awgn`,
  `theorem5_part1_complete`, `stein_poisson_interp_fourth_order`,
  `poisson_gaussian_third_order_expansion`, `symBinaryCorrection_odd`,
  `poisson_binary_divergence_expansion`, `poisson_binary_contrast_O_inv_sq`,
  `theorem5_part1_neighborhood_counts`, `theorem5_part1_regular_contact_limit`,
  `symBinaryGaussContrast_unique_transverse`, `theorem5_part2_complete`,
  `theorem5_part1_regular_support_convergence`, `theorem5_poisson_binary_to_ternary`.
* **Theorem 6** (`LinearUpperBound`, `LinearUpperBoundParseval`, `EntireGapSecondDeriv`,
  `LinearUpperBoundFull`, `HalfLineExistence`):
  `theorem5_kappa_lt`, `theorem5_combined_lt`, `displacedDisk_zero_count_bound`,
  `upperDisk_atom_count_bound`, `lowerSegment_atom_count_le`, `theorem6_linear_upper_full`,
  `theorem6_linear_upper_complete`.
* **Theorem 7** (`GapDepthCore`, `GapDepthJensen`, `GapDepthStep1`, `GapDepthStep3`,
  `GapDepthFull`, `GapDepthLowCap`):
  `theorem6_part1_gaussian_growth`, `theorem7_part2_local_atom_count_optimizer`,
  `theorem7_part3_global_gap_depth_bound`, `low_intensity_atom_count_le`,
  `theorem7_part3_complete`.
* **Corollary 2** (`GapDepthJensen`, `Corollary2Full`):
  `corollary2_sublinearity_reduction_full`, `corollary2_gap_depth_sharp_full`.

Every exported declaration is audited below to depend solely on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
-/

-- Standard-axiom audit across all exported theorems.
run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    -- Theorem 1
    ``InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak.eventually_optimizer_support_gt,
    -- Lemma 1
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_le_diag_exp,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.diag_exp_le_poissonPmf,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.rootCellMass_rescaled_le_exp_one,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.rescaledOutput_le_envelope,
    -- CitedInputs non-vacuity checks
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.shamaiOptimizer_witness_one_one,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lapidothMoser_model_tendsto,
    -- Lemma 2 (Parts 1, 2, 3)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaMeasure_poisson_lintegral,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaMeasure_poisson_integral,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaMeasure_unitCell_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaMeasure_Icc_lt_top,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaDualGap_nonneg,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaDualGap_le_exp_neg,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma2_part2_digamma_KL,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma2_part2_digamma_KL_zero,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.abs_div_le_abs_log_one_add,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symKL_ge_sq_div,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symKL_ge_half_min_sq_abs,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.digammaWeight_ge_inv_one_add_sqrt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma2_part3_discrete_lipschitz_upgrade,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.exists_global_dom_const,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.rescaledLogRatio_quad_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.bulk_ratio_lipschitz,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.commutator_identity,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.abs_commutatorOp_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma2_part3_pass1,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma2_part3_full,
    -- Lemma 3
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centralBinomWeight_mul_poissonPmf_mul_poissonPmf,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasSum_centralBinomWeight_poissonPmf,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.tsum_centralBinomWeight_poissonPmf_le_one,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.weightedPoisson_inner_eq_evenGaussConv,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centralBinomWeight_mul_digammaWeight_zero_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binetH_nonneg,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binetH_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binetH_ge,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma3_log_margin_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binet_digamma_nat,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binet_log_gamma_half_nat,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centralBinomWeight_mul_digammaWeight_lt_c₀,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centralBinomWeight_mul_digammaWeight_asymptotic,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.weightedPoissonSignedOp_inner_eq_evenGaussConvSigned,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.weightedPoissonSignedOp_l2_eq_plancherel,
    -- Lemma 4 (Complex Binet, Mellin Asymptotics & Fourier Density Identification)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.saddlePhase_le_neg_sq_div_four,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.saddlePhase_le_linear_tail,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.saddlePhase_tail_exponent_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.saddlePhase_uniform_envelope,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.saddlePhase_dominator_integrable,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binet_digamma_real,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binet_digamma_complex,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.complex_binet_digamma_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.mellinRhoDensity_mul_sqrt_bdd,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.tendsto_sqrt_mul_mellinRhoDensity_atTop,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.mellinRhoRoot_bdd_and_tendsto,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.measure_eq_withDensity_of_integrable_charFun,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lemma4_digamma_density_full,
    -- Theorem 2 (Exponential Interior Flatness)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gammaWeightH_diag_antitone,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gammaWeightH_diag_gt_00125,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gammaWeightH_diag_lt_125,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gammaWeightH_high_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gammaWeightH_low_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.cauchy_hermite_margin_certified,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gamma_weight_poisson_conjugation,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem2_quadratic_energy_closing,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem2_count_flatness_from_weighted_l2,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gamma_conjugation_factor_and_weight_bounds,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.WMinus_WPlus_eq_conj,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.WMinus_WPlus_inner_eq_gauss,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.kkt_energy_and_remainder_bounds,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.probHermite_cauchy_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hermite_kernel_plancherel,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.evenHermiteConvDiff_l2_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.FMinus_FPlus_diff_l2_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.WMinus_WPlus_inner_lower,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem2_exp_flatness_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem2_exp_flatness_fractional,
    -- Theorem 3 & Corollary 1 (Deconvolution, A^{2/3} Lower Bound & Tradeoff)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.integral_fejerHat_mul_cos,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.abs_deconvKernel_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.integral_deconvKernel_mul_gaussPdf,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.sq_sqrt_sub_le_relativeTerm,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem3_reciprocal_atom_lower_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem3ConstInf_pos,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem3ConstBeta_pos,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.kl_output_le_capacity_gap,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.weighted_l2_rescaled_diff_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.l1_output_diff_le_two_sqrt_eps,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.l2_deconvKernel_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.tail_l1_deconvKernel_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.middle_half_mass_lower_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.reference_deconv_integral_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.deconv_atom_mass_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.subinterval_mass_lower_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary1_tradeoff_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.cor1_const_gt_0116,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary1_intermediate_liminf_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem3_a23_lower_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem3_exact_lower_full,
    -- Proposition 1 (Localized Moment Compression & Epsilon-Capacity Consequences)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasSum_poissonPmf_chi2_gram,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.moment_matching_chi2_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.exists_sparse_moment_matching_convex_decomp,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binEntropyNats_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.countableRelativeEntropy_le_chi2,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.tilted_KL_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.compression_const_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.moment_compression_eps_params,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.proposition1_moment_compression,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.proposition1_eps_capacity_support_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.minSupportEps_le_universal,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.minSupportEps_tradeoff_upper,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.minSupportEps_stretched_exp_upper,
    -- Theorem 4 (Gaussian Edge Limit Uniqueness, Structural Properties & Peak-Layer Count)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_F_neg_one_gt_half,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_atom_zero_lt_one,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_peak_layer_jensen_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.bilateral_laplace_uniqueness,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.continuous_eq_of_symKL_Iic_tendsto_zero,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_F_deriv_neg,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_F_unbounded_support,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_kkt_uniqueness,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfline_kkt_uniqueness_unconditional,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.peakAnalyticGap_tendsto_pointwise,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.extract_halfline_limit_subseq,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.peakAnalyticGap_neg_one_ge_quarter,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_peak_layer_jensen_count,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_edge_limit_complete,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_halfline_gaussian_kkt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_poisson_edge_convergence,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_awgn_edge_convergence_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem4_common_peak_layer_count,
    -- Proposition 2 (Explicit Two-Point Curvature Criterion, Existence & Uniqueness)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.twoPointGamma_nonneg_of_le_two_sqrt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.twoPointPsi_second_diff_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.hasDerivAt_poissonExpectation,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonKL_twoPointQ_eq,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonKL_twoPointQ_secant_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.dtpcMINats_le_binaryMI_sub_gap,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.twoPoint_optimality_and_gap,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.exists_binary_kkt_maximizer,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.proposition2_two_point_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.proposition2_two_point_borel,
    -- Theorem 5 (old 7: Bounded-Width Support Transfer & Binary-to-Ternary Transition)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.awgnKKTGap_contacts,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_part1_neighborhood_counts,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_part1_regular_contact_limit,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_unique_transverse,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonLLRFirstOrder_odd,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_odd_contrast_cancellation,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonStdLLR_expansion_error,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_amplitude_threshold_expansion,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.card_zeros_Ioo_le_of_iteratedDeriv_ne_zero,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.support_transfer_interior_atom_cap,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.support_transfer_endpoint_atom_cap,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stein_pairing_odd_sech_sq_pos,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.transverse_zero_rate,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.bifurcation_quadratic_gain,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_support_transfer_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_threshold_expansion_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.complex_poisson_local_limit,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonCenteredKKTC_tendsto_uniform,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonCenteredKKT_Cm_tendsto,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.awgn_kkt_uniqueness,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPrior_tendsto_awgn,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_part1_complete,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stein_poisson_interp_core,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stein_poisson_interp_fourth_order,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_gaussian_third_order_expansion,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryCorrection_odd,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_divergence_expansion,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_contrast_O_inv_sq,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_part2_complete,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_part1_regular_support_convergence,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_poisson_binary_to_ternary,
    -- Theorem 6 (old 5: Improved Linear Upper Bound 0.692 A + O(√A))
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_kappa_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_combined_lt,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.displacedMobius_norm_boundary,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.displacedMobius_at_L0,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.rolle_second_deriv_zeros_lower_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem5_linear_upper_bound_assembly,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.upperDiskJ_eq_circle_average,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.kappaSeries_eq_circle_average,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.upperDisk_circleAverage_norm_sub_re,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.displacedMobiusInv_circleAverage_norm,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.displacedDisk_zero_count_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.upperDisk_atom_count_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.entireGapSecondDeriv_differentiable_and_growth,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.entireGapSecondDeriv_real_eq,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.rolle_zeros_of_shamaiOptimizer,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.entireGapSecondDeriv_poly_growth,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.lowerSegment_atom_count_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem6_linear_upper_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem6_linear_upper_complete,
    -- Theorem 7 & Corollary 2 (old 6 & Cor 1: Root-Coordinate Growth, Gap Depth & Sharpness)
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.complex_root_norm_sub_re,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.norm_complexPoissonPmf_root,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.outputMoment_sq_le_mul,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.log_outputMoment_second_diff_nonneg,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.inv_exp_sqrt_le_poissonPmf_diag,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.circleAverage_im_sq_div_two,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.jensen_gaussian_divisor_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gapDepth_window_params,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem6_part1_gaussian_growth,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem6_part2_local_atom_count,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem6_window_union_count,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.jensen_exp_norm_sub_re_divisor_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary1_sublinearity_reduction,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary1_unconditional_lower,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_part2_local_atom_count_optimizer,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_part3_global_gap_depth_bound,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.low_intensity_atom_count_le,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_part3_complete,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_sublinearity_reduction_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_gap_depth_sharp_full,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_poisson_root_gap_depth_count,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.root_gap_window_leading_term,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_upper,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_lower,
    ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_order
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
