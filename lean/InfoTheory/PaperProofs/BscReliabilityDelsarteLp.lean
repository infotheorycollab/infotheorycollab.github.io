import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Sandwich
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BscOperationalSandwich
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ShorteningTuran
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ShorteningEnergy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamorodnitskyNearZero
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SampledPairSum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamplingExpectation
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EqualWeightPair
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.FiniteConverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.AsymptoticConverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarboux
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukJacobi
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxKernel
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxEnvelope
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxAsymptotic
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxLimit
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxSaturation
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxCodeSaturation
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxBscTheorem
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteBinomialEnergy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukCauchy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoConcavity
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CodeKernelSpectrum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RealizableSpectrum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteLeftLimits
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyRealizable
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoOptimalCodes
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoGeneralTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoBecTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoUnconditionalTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListPartition
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedDivergences
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListChangeMeasure
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListAsymptotic
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonConditional
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxCappedSpectra
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyPrimal
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DualConcentration
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DualShellBound
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyDual
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteEnergyLimit
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonUpperStrip
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonLowerStrip
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonAnalytic
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonCertifiedRanges
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonHighNoise
import Lean.Util.CollectAxioms

/-!
# Delsarte Linear Programming, Shortening–Turán Spectra, and Subcritical Reliability Bounds
# for the Binary Symmetric Channel

Entry module for the Lean results and supporting lemmas of
`paper/bsc-reliability-delsarte-lp/main.tex`. The paper's verification map records
which printed statements these results cover.

- **Proposition 1** (`Sandwich.lean`):
  - `burnashev_L_eq_h2` — `L(ω) = h₂(ω)`
  - `bsc_operational_sandwich`, `bsc_sandwich_gap_interval` (`BscOperationalSandwich.lean`)
    — the sandwich, width and exact gap interval for the actual BSC optimal-error exponents
  - `distance_only_obstruction`, `straight_line_obstruction` — exact distance-only obstruction
  - `SD_mono_M`, `repeats_never_beat_delsarte`, and `code_energy_le_delsarte_left_limits`
    — Section 2 repeats normalization and both left-limit comparisons
- **Theorem 1 & Corollary 1** (`ShorteningTuran.lean`):
  - `turan_sum_deg_plus_one`, `shortening_turan_finite` — finite shortening–Turán spectral inequality
  - `shortening_turan_asymptotic` (`ShorteningEnergy.lean`) — both optimal-energy exponents
  - `psi_maximizer` — unique maximizer `ξ_max(θ, δ, z)` of `φ_θ`
  - `chain_identity_base2`, `gv_lossless_psi`, `gv_lossless_infimum` — base-2 chain identity & GV-losslessness
- **Theorem 2** (`Barrier.lean` and `SamorodnitskyNearZero.lean`):
  - `krawtchoukNorm_abs_le_one`, `delsarte_mass_le_two_pow`, `delsarte_deletion_finite`, `delsarte_deletion_energy`
  - `samorodnitsky_weighted_energy_lower`, `FD_plus_le_of_hard_distance_rate`
    — the weighted spectrum witness and the asymptotic deletion bound for the actual LP
  - `bsc_samorodnitsky_primal_barrier`, `bsc_samorodnitsky_barrier_fraction`
    — the strict barrier against the canonical Gallager lower bound and at least half of `[R_x, R_2(p))`
  - `samorodnitsky_mrrw_near_zero_corridor`, `delsarte_expurgated_gap_ratio`, `bsc_expurgated_gap_order`
    — both LP branches in the near-zero corridor and the exact expurgated comparison
- **Theorem 3** (`SampledPairSum.lean`):
  - `bonferroni_rank_counting`, `Pe_le_Sz` — exact rank-counting Bonferroni & `P_e ≤ S_z`
  - `trace_cube_le_frobenius_rpow` — double Cauchy–Schwarz trace-cube bound
  - `sum_bernWeight_superset`, `bernoulli_sampling_optimize` — Bernoulli subcode sampling converse
  - `bernoulli_likelihood_overlap`, `sampled_pair_sum_of_overlap_bounds` (`SamplingExpectation.lean`)
    — sampled likelihood inequality and assembly from the pair and triple bounds
  - `equal_weight_pair_overlap_lower`, `equal_weight_pair_sum_lower` (`EqualWeightPair.lean`)
    — the codeword and codebook pair-overlap lower bounds
  - `triple_overlap_le_distance_product`, `triple_overlap_sum_upper` (`TripleOverlap.lean`)
    — the product-channel and codebook triple-overlap upper bounds
  - `finite_sampled_pair_sum_converse` (`FiniteConverse.lean`) — both bounds in Theorem 3(1)
  - `sampled_pair_sum_asymptotic` (`AsymptoticConverse.lean`) — the liminf and limsup comparisons in Theorem 3(2)
- **Theorem 4 & Appendix A** (`ChristoffelDarboux.lean`):
  - `krawtchouk_tridiagonal_root_bracket` (`KrawtchoukJacobi.lean`) — the full real-root bracket
  - `krawtchouk_christoffel_darboux_div`, `krawtchouk_christoffel_darboux_point` — the kernel identity and balanced cutoff
  - `christoffel_darboux_shell_envelope` — the printed estimate below the cutoff
  - `tendsto_christoffelDarbouxCutoffEnvelope`, `cd_finish_scalar_upper_bound`
    — the shell prefactor exponent and both contour-rate endpoint comparisons
  - `christoffelDarboux_energy_finite`, `FD_plus_christoffelDarboux_bound`
    — the explicit nonnegative certificate and its actual LP limit upper bound
  - `SD_le_binomial_energy`, `binomial_lower_Delsarte_exponents`
    — the binomial-spectrum lower bound on both LP exponent branches
  - `FD_christoffelDarboux_saturation` — the equality of both LP exponents above the first MRRW rate
  - `cauchy_circle_modulus_max`, `cauchy_circle_r_identities` — Lemma `lem:cauchy_circle`
  - `krawtchouk_cauchy_circle_bounds` — both real-argument bounds in Lemma `lem:cauchy_circle`
  - `cd_dual_energy_finite`, `cd_exponent_cancellation`, `cd_exact_collapse` — Theorem 4
- **Theorem 5 & Appendix B** (`BisoTransfer.lean`):
  - `biso_transfer_from_energy_anchor` — Theorem 5(1) on the actual energy and ML exponents
  - `energy_minimizers_attain_reliability` — any sequence of energy-minimizing encoders
  - `bec_transfer_from_energy_anchor` — the actual erasure-channel application
  - `code_pair_kernel_walsh_sum`, `aParam_sub_rate_le_F_minus`, `F_plus_le_above_aParam`
    — the indexed-code calculations in Section 2
  - `indexedDistanceSpectrum_moment_nonneg`, `indexedDistanceSpectrum_energy`,
    `min_half_SD_le_code_energy` — the realizable spectrum and the finite comparison with repetitions
  - `tilted_straight_line_from_printed` — Lemma `lem:tilted_sl` for the operational optimum
  - `prefix_list_partition` — the finite prefix-list partition inequality in Appendix B
  - `tilted_divergence_reference`, `tilted_divergence_original` — the two Appendix B means
  - `PeListStar_ge_tilted_change`, `PeListStar_ge_tilted_chebyshev` — finite tilted list-error bounds
  - `kappaW_le_kappaBSC`, `kappa_bsc_strict_anti`, `R1_div_az_strict_anti` — Lemma 5
  - `bscDMC_kappaW_eq_kappaBSC`, `kappaW_bounds` — exact BSC coefficient and general DMC interval
  - `biso_transfer_monotone_propagation` — Theorem 5(2) monotone propagation
- **Theorems 6–8, Lemma 1, & Appendix C** (`SalmonConditional.lean`, conditional on `SalmonHypothesisH1`/`H2`):
  - `box_capped_spectra` (`BoxCappedSpectra.lean`) — Theorem 6, using only the potential concentration
    and one-sided derivative data of `SalmonBoxConcentration`, with finite duality in `BoxCappedDuality.lean`
  - `binom_shell_tail_le_rpow_Gz`, `box_capped_primal_exponent` (`BoxEnergyPrimal.lean`)
    — the finite binomial estimate and the primal half of Theorem 7
  - `hard_dual_norm_subexponential` (`DualConcentration.lean`) — the dual norm estimate in Theorem 7
  - `hard_dual_shell_ratio_le` (`DualShellBound.lean`) — the uniform weighted-shell estimate
  - `schwarz_pick_u_deriv_le_one`, `salmon_potential_bound` — Lemma 1
  - `SalmonUpperStrip.lean` and `SalmonLowerStrip.lean` — both analytic extensions, norm bounds and right endpoints in Lemma 1
  - `bern_chernoff_exact`, `dual_shell_ratio_le_Gz`, `exact_delsarte_energy_limit`
    — Theorem 7 for the actual optimum and exact ceiling message count
  - `reliability_le_of_salmon` — both operational reliability converses in Theorem 8(1)
  - `biso_transfer_at_salmon_threshold`, `salmon_biso_transfer_certified`, `salmon_bec_transfer_certified`
    — the general BISO criterion and the printed BSC and BEC ranges in Theorem 8(2)
  - `salmon_high_noise_for_burnashev_threshold` — the high-noise limits and fourth-order threshold gain
-/

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let results : List Name := [
    -- Proposition 1 & Section 2
    ``burnashev_L_eq_h2,
    ``unified_burnashev_sandwich,
    ``sandwich_width_bound,
    ``bscLpRate_distance_inverse,
    ``gvDistance_spec,
    ``bscLpDistance_spec,
    ``PeStar_eq_distinct,
    ``reliability_eq_distinct,
    ``bsc_operational_sandwich,
    ``bsc_sandwich_open_random_coding_interval,
    ``bsc_sandwich_gap_interval,
    ``distance_only_obstruction,
    ``straight_line_obstruction,
    ``SD_mono_M,
    ``repeats_never_beat_delsarte,
    ``code_energy_le_delsarte_left_limits,
    -- Theorem 1 & Corollary 1
    ``shortening_turan_finite,
    ``shortening_SzStar_lower,
    ``shortening_turan_asymptotic,
    ``psi_maximizer,
    ``chain_identity_base2,
    ``gv_lossless_psi,
    ``gv_lossless_opt,
    ``gv_lossless_lower,
    ``gv_lossless_infimum,
    -- Theorem 2
    ``delsarte_deletion_finite,
    ``delsarte_deletion_energy,
    ``rS_blocks_half_open_segment,
    ``samorodnitsky_barrier,
    ``near_zero_lp_scaling_from_asymp,
    ``delsarteFeasible_scale_offDiagonal,
    ``FD_minus_ge_of_hard_spectra,
    ``samorodnitsky_hard_energy_lower,
    ``samorodnitsky_weighted_energy_lower,
    ``FD_plus_le_of_hard_distance_rate,
    ``rate_le_hard_distance_limsup,
    ``bsc_samorodnitsky_primal_barrier,
    ``bsc_samorodnitsky_barrier_fraction,
    ``samorodnitsky_mrrw_near_zero_corridor,
    ``delsarte_expurgated_gap_ratio,
    ``bsc_expurgated_gap_order,
    -- Theorem 3
    ``bonferroni_rank_counting,
    ``Pe_le_Sz,
    ``trace_cube_le_frobenius_rpow,
    ``sum_bernWeight_superset,
    ``bernoulli_sampling_optimize,
    ``bernoulli_Dval_le,
    ``bernoulli_rank_counting,
    ``bernoulli_likelihood_overlap,
    ``sampled_pair_sum_of_overlap_bounds,
    ``outputHistogram_collision_lower,
    ``paired_product_overlap_lower,
    ``equal_weight_pair_overlap_lower,
    ``equal_weight_pair_sum_lower,
    ``trace_cube_eq_six_sum_increasing,
    ``triple_overlap_le_distance_product,
    ``triple_overlap_sum_upper,
    ``finite_sampled_pair_sum_converse,
    ``energy_exponents_rate_comparison,
    ``pruned_rate_asymptotic,
    ``sampled_pair_sum_asymptotic,
    -- Theorem 4 & Appendix A
    ``gershgorin_tridiagonal_bound,
    ``rayleigh_tridiagonal_bound,
    ``krawtchouk_tridiagonal_root_bracket,
    ``krawtchouk_christoffel_darboux,
    ``krawtchouk_christoffel_darboux_div,
    ``krawtchouk_christoffel_darboux_point,
    ``christoffel_darboux_shell_envelope,
    ``tendsto_log2_choose_floor,
    ``eventually_krawtchouk_smallestRoot_linear,
    ``tendsto_christoffelDarbouxCutoffEnvelope,
    ``exists_cd_entropy_inverse,
    ``cd_identify_mrrw_cutoff,
    ``cd_remove_contour_rate,
    ``cd_finish_scalar_upper_bound,
    ``krawtchouk_mul_eq_norm_sum,
    ``cdCertificateCoeffs_nonneg,
    ``cdCertificate_eq_norm_sum,
    ``cdCertificateCoeffs_zero,
    ``christoffelDarboux_energy_finite,
    ``FD_plus_christoffelDarboux_bound,
    ``SD_le_binomial_energy,
    ``binomial_lower_Delsarte_exponents,
    ``mrrw1_zero,
    ``FD_christoffelDarboux_saturation,
    ``mrrw1_half,
    ``mrrw1_strictAnti,
    ``F_christoffelDarboux_saturation,
    ``christoffelDarboux_energy_saturation,
    ``mrrw1_distance_inverse,
    ``bsc_christoffelDarboux_energy,
    ``cauchy_circle_modulus_max,
    ``cauchy_circle_r_identities,
    ``krawtchouk_cauchy_circle_bounds_of_radius,
    ``krawtchouk_cauchy_circle_bounds,
    ``cd_dual_energy_finite,
    ``cd_exponent_cancellation,
    ``cd_exact_collapse,
    -- Theorem 5 & Appendix B
    ``t_bsc_gt_half_az,
    ``biso_transfer_general,
    ``code_pair_kernel_walsh_sum,
    ``code_pair_kernel_sum_eq_energy,
    ``aParam_sub_rate_le_F_minus,
    ``F_plus_le_above_aParam,
    ``indexedDistanceSpectrum_moment_nonneg,
    ``indexedDistanceSpectrum_energy,
    ``min_half_SD_le_code_energy,
    ``F_plus_le_of_smaller_rate_SD_limsup,
    ``code_energy_le_of_Delsarte_limits,
    ``code_energy_eq_above_Jq_of_Delsarte_limits,
    ``energy_minimizers_attain_reliability,
    ``biso_transfer_from_energy_anchor,
    ``paperBEC_zCoeff,
    ``paperBEC_kappa,
    ``paperBEC_tW,
    ``bec_transfer_threshold_root,
    ``bec_R1_le_half_cutoff,
    ``bec_transfer_from_energy_anchor,
    ``bec_transfer_of_code_saturation,
    ``bec_transfer_above_root,
    ``continuousAt_kappaBSC,
    ``continuousAt_aParam,
    ``biso_threshold_unique,
    ``biso_threshold_anchor,
    ``bsc_two_thirds_crossover_iff,
    ``biso_transfer_above_two_thirds,
    ``biso_transfer_above_root,
    ``biso_unconditional_transfer,
    ``bec_unconditional_transfer,
    ``tilted_channel_row_sum,
    ``tilted_sl_limit,
    ``PeStar_mono_message_count,
    ``prefix_list_partition,
    ``tilted_divergence_reference,
    ``tilted_divergence_original,
    ``tilted_tW_lt_one,
    ``PeListStar_ge_tilted_change,
    ``PeListStar_ge_tilted_chebyshev,
    ``tilted_straight_line_from_printed,
    ``kappaW_le_kappaBSC,
    ``bscDMC_zCoeff,
    ``bscDMC_momentA_third_eq,
    ``bscDMC_kappaW_eq_kappaBSC,
    ``kappaW_bounds,
    ``kappa_bsc_v_strictMono,
    ``kappa_bsc_strict_anti,
    ``R1_div_az_strict_anti,
    ``biso_transfer_monotone_propagation,
    -- Theorems 6–8, Lemma 1, & Appendix C
    ``SalmonHypothesisH1.dInv_continuous,
    ``fourier_extraction_bound,
    ``low_shell_tail_bound,
    ``box_capped_dual_lower,
    ``delsarte_box_primal_of_dual_lower,
    ``box_capped_primal_of_dual_lower,
    ``box_capped_spectra,
    ``binom_shell_tail_le_rpow_Gz,
    ``box_capped_primal_exponent,
    ``FD_minus_ge_of_salmon_box_capped,
    ``effective_dual_rate_gt_of_cutoff,
    ``hard_dual_norm_subexponential,
    ``hard_dual_shell_ratio_le,
    ``eventually_SD_exponent_lt_of_hard_dual,
    ``box_energy_limit_of_potential,
    ``exact_delsarte_energy_limit,
    ``salmon_hard_dual_with_subexponential_norm,
    ``salmon_upperStrip_analyticOnNhd,
    ``salmon_upper_zero_eq_right_derivative,
    ``salmon_upperStrip_norm_le_of_positive_half,
    ``salmonLowerMap_analyticOnNhd,
    ``salmonLowerMap_norm_le_of_positive_half,
    ``salmonLowerMap_zero_eq_right_derivative,
    ``schwarz_pick_u_deriv_le_one,
    ``salmonObstacle_shift_le,
    ``salmon_minorant_lipschitz,
    ``norm_complexGradient_le_one,
    ``hasDerivAt_realAxis_of_complexGradient,
    ``strip_schwarz_pick_real,
    ``potential_bound_of_schwarz_pick,
    ``schwarz_pick_potential_bound_of_printed,
    ``salmon_potential_bound,
    ``bern_chernoff_exact,
    ``dual_shell_ratio_le_Gz,
    ``exact_asymptotic_FD,
    ``operational_salmon_converse,
    ``operational_salmon_transfer,
    ``elliptic_fourth_order_algebra,
    ``reliability_le_of_salmon,
    ``samorodnitsky_tilt_le_salmon_threshold,
    ``biso_transfer_at_salmon_threshold,
    ``bec_transfer_at_salmon_threshold,
    ``salmon_biso_crossover,
    ``salmon_bec_crossover,
    ``salmon_biso_certified_range,
    ``salmon_bsc_certified_range,
    ``salmon_bec_certified_range,
    ``salmon_biso_transfer_certified,
    ``salmon_bec_transfer_certified,
    ``salmon_J_lt_burnashev_threshold,
    ``elliptic_rate_gap_remainder,
    ``elliptic_rate_gap_offset_ratio,
    ``elliptic_rate_div_cutoff_tendsto_zero,
    ``kappaBSC_tendsto_one,
    ``salmon_high_noise_for_burnashev_threshold
  ]
  for result in results do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
