import InfoTheory.PaperProofs.QubitOutputEntanglementBreaking
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SupportAndSteering
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.EBBoxAndChoi
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SpinCovariant
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PinchingAndChi2
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.OneSidedAndStability
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.BarrierAndCPExclusion
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PencilAndTwoKraus
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.DepolarizingFactorization
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Chi2Covariance
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.BarrierMatrix
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Chi2Matrix
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.ChoiExtrema

/-!
# Classical Capacity Additivity Bounds for Qubit-Output Quantum Channels

Entry-point verification module for the manuscript
*Additivity Bounds for Qubit-Output Quantum Channels: Bloch Radii and Steering Barriers*.

## Paper-to-Lean Map (Honest Scope)

- **Foundations (`Basic.lean`, `CitedInputs.lean`)**:
  Shared channel/entropy lemmas `(L-a)` (`natEntropy_qubitFromBloch`,
  `minOutNat_eq_bNat_maxBlochRadius`), `(L-b)` (`natEntropy_unitary_conj`, `natEntropy_kronMat`,
  `minOutNatTensor_comm`, `minOutNatTensor_le_add`, `additivityGap_nonneg`),
  `isMeasureAndPrepare_ppt`, `isMeasureAndPrepare_choi_ppt`, positive-dimension-guarded cited
  literature hypotheses, and unconditional non-vacuity instances for each cited input.
- **Proposition 1** (Support restriction & Choi rank `≥ r + 1`):
  `prop_support_minOut_ge_max`, `prop_support_pure_output_additive`, `restrictChannel`,
  `prop_support_restriction_gap`, `stinespringOutput_det_eq_zero_of_dep`,
  `prop_support_choi_rank_ge_succ`, `prop_support_channel_numKraus_ge_succ`
  (with positive-dimension-guarded `GourRoyEFMonotonicity` as explicit cited input).
- **Lemma 1** (Rescaled block-positivity & directional covariance):
  `lem_steering_rescaled_blockPositive`, `twoQubitFromParams_expect`,
  `lem_steering_blockPositive_iff_ellipsoid`, `lem_steering_directional_covariance`.
- **Theorem 1** (Sharp Choi-spectrum bounds, off-center 6-outcome EB box, shifted-center aligned
  box, sharp off-center ball, `R ≤ 1/3` strong additivity of `S_min` and `χ`, and depolarizing
  sharpness):
  `unnormChoiMat_quadForm_eq`, `thm_eb_box_choi_bounds`, `thm_eb_box_choi_ppt_of_third`,
  `thm_eb_box_off_center`, `thm_eb_box_aligned`, `thm_eb_box_ball_sharp`, `thm_eb_box_ball`,
  `thm_eb_box_radius_third_strong_additivity`, `thm_eb_box_depol_sharpness`,
  `thm_eb_box_depol_radius_and_not_eb`,
  plus `InfoTheory.PaperProofs.QubitOutputEntanglementBreaking.measurePrepare_of_small_adjPauli`
  (with positive-dimension-guarded `ShorEBAdditivity` as explicit cited input).
- **Theorem 2** (Depolarizing shrinkage `Q`, spectral slack, `(R, Q)` scaling, exact PPT &
  `d ≤ 3` EB boundary, and `SU(2)`-covariant spectrum/rank steps):
  `choiCP_proved`, `tensor_precompose`, `thm_spin_factorization`, `thm_spin_depol_gap_spectral`,
  `thm_spin_radius_le_shrinkage`, `thm_spin_spectral_slack`,
  `thm_spin_depol_scaling_spectral`, `qubit_partial_transpose_reduction`, `qubit_ppt_iff_choi_upper`,
  `thm_spin_ppt_boundary`, `thm_spin_eb_boundary_le_three`, `spinRaisingMat_rank`,
  `thm_spin_su2_covariant_spectrum`
  (with `KingDepolAdditivity`, `HorodeckiPPTSeparability` as explicit cited inputs;
  the spectral-overlap sandwich and full `SU(2)` classification remain analytic).
- **Lemma 2** (Sharp block-pinching scalar/series ingredients):
  `lem_pinching_scalar_sharpness`, `lem_pinching_integral_rep`, `gPinch_anti_right`,
  `lem_pinching_pointwise_series_le`, `lem_pinching_scalar_antideriv`
  (with `BeigiInterpolation` as explicit cited input; full matrix-level inequality remains analytic).
- **Lemma 3** (Sandwiched-`χ²` polytope ceiling & Möbius convexity scalar steps):
  `covariance_polytope_of_rescaled_blockPositive`, `lem_sandwiched_chi2_matrix_ceiling`,
  `lem_sandwiched_chi2_mobius_bound`, `phiFun_ge_one_add_third`,
  `hasDerivAt_phiFun`, `phiQuad_antitone`, `lem_sandwiched_chi2_E_convex`,
  `lem_sandwiched_chi2_master_mobius`
  (with `SandwichedRenyiBound`; full channel-state derivation remains analytic).
- **Theorem 3** (Scalar/algebraic ingredients of one-sided `R ≤ 1/2`, `R ≤ 3/5` stability,
  and four-input NPT witness matrices):
  `thm_one_sided_K_norm_bound`, `thm_one_sided_coupled_steering`,
  `thm_one_sided_steering_S_bound`, `thm_one_sided_row_P_bound`, `gPinch_one_le`,
  `thm_one_sided_moderate_small_v`, `thm_one_sided_cubic_stability`,
  `thm_one_sided_stability_three_fifths`, `thm_one_sided_four_input_npt_witness`
  (channel-level entropy inequalities remain analytic + certified rational boxes).
- **Theorem 4** (One-sided BP sharpness arbitrarily close to `S = 1`, rational barrier states at
  `R = 13/20`, strict monotonicity / uniqueness of the rank-3 onset `R_BP`, and CP saturation
  scalar inequalities):
  `tauEntropy_zero`, `pureState_transposeOutput_blockPositive`, `tauEntropy_hasDerivAt_zero`,
  `thm_barrier_one_sided_matrix`, `thm_barrier_one_sided_sharpness`, `thm_barrier_rational_states`,
  `thm_barrier_rank3_onset_strictAnti`, `thm_barrier_cp_saturation`, `thm_barrier_cp_excludes`.
- **Lemma 4 & Theorem 5** (Stinespring-pencil scalar/integral ingredients, spectral-floor
  combination, and Ky Fan tangent step):
  `lem_pencil_antipodal_algebra`, `lem_pencil_avg_lower_bound`, `lem_pencil_polar_ftc`,
  `thm_pencil_mobius_integral_le`, `thm_pencil_spectral_floor_from_two_bounds`,
  `thm_pencil_constants_and_floors`, `fNat_le_tangent`, `fTangent_le_tangent`,
  `thm_pencil_ky_fan_mismatch`, `thm_pencil_small_P_check`
  (holomorphic operator integral and channel-level entropy inequality remain analytic + certified
  rational boxes).
- **Corollary 1** (Two-Kraus-operator entropic thresholds):
  `bNat_strictAntiOn`, `bBits_le_iff_radius_le`, `cor_two_kraus_part1` (full part 1 additivity
  via two-sided `KMNRComplementarity` and `ShorEBAdditivity`), `cor_two_kraus_thresholds`
  (two-sided complementarity transfer for parts 2–3).
-/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name := #[
    -- Basic & promoted partial-transpose reduction + (L-a)/(L-b) shared lemmas
    ``qubit_partial_transpose_reduction,
    ``qubit_ppt_iff_choi_upper,
    ``qubitFromBloch_posSemidef_iff,
    ``natEntropy_unitary_conj,
    ``natEntropy_kronMat,
    ``minOutNatTensor_comm,
    ``minOutNatTensor_le_add,
    ``additivityGap_nonneg,
    ``natEntropy_qubitFromBloch,
    ``minOutNat_eq_bNat_maxBlochRadius,
    ``isMeasureAndPrepare_ppt,
    ``isMeasureAndPrepare_choi_ppt,
    -- CitedInputs non-vacuity
    ``gourRoy_id_instance,
    ``kingDepol_id_instance,
    ``choiCP_id_instance,
    ``horodeckiPPT_const_instance,
    ``beigiInterpolation_k_one,
    ``horodecki_pure_instance,
    ``sandwichedRenyi_product_instance,
    ``kyFan_diag_instance,
    ``kmnr_id_instance,
    -- Proposition 1
    ``prop_support_minOut_ge_max,
    ``prop_support_pure_output_additive,
    ``prop_support_restriction_gap,
    ``stinespringOutput_det_eq_zero_of_dep,
    ``prop_support_choi_rank_ge_succ,
    ``prop_support_channel_numKraus_ge_succ,
    -- Lemma 1
    ``twoQubitFromParams_expect,
    ``lem_steering_rescaled_blockPositive,
    ``lem_steering_blockPositive_iff_ellipsoid,
    ``lem_steering_directional_covariance,
    -- Theorem 1
    ``InfoTheory.PaperProofs.QubitOutputEntanglementBreaking.measurePrepare_of_small_adjPauli,
    ``unnormChoiMat_quadForm_eq,
    ``thm_eb_box_choi_bounds,
    ``thm_eb_box_choi_ppt_of_third,
    ``thm_eb_box_off_center,
    ``thm_eb_box_aligned,
    ``thm_eb_box_ball_sharp,
    ``thm_eb_box_ball,
    ``thm_eb_box_radius_third_strong_additivity,
    ``thm_eb_box_depol_sharpness,
    ``thm_eb_box_depol_radius_and_not_eb,
    -- Theorem 2
    ``choiMat_posSemidef,
    ``choiCP_proved,
    ``tensor_precompose,
    ``choiMinimum_rayleigh_lower,
    ``thm_spin_factorization,
    ``thm_spin_depol_gap_spectral,
    ``thm_spin_depol_gap_bound,
    ``thm_spin_radius_le_shrinkage,
    ``thm_spin_spectral_slack,
    ``choiMat_depolarization,
    ``thm_spin_depol_scaling_spectral,
    ``spinRaisingMat_rank,
    ``thm_spin_depol_scaling,
    ``thm_spin_ppt_boundary,
    ``thm_spin_eb_boundary_le_three,
    ``spinRaisingMat_rank_ge,
    ``thm_spin_su2_covariant_spectrum,
    -- Lemma 2
    ``lem_pinching_scalar_sharpness,
    ``lem_pinching_integral_rep,
    ``gPinch_anti_right,
    ``lem_pinching_pointwise_series_le,
    ``lem_pinching_scalar_antideriv,
    -- Lemma 3
    ``covariance_polytope_of_rescaled_blockPositive,
    ``lem_sandwiched_chi2_ceiling_blockPositive,
    ``twoQubit_covarianceMatrix,
    ``twoQubit_partialTraces,
    ``lem_sandwiched_chi2_matrix_ceiling,
    ``lem_sandwiched_chi2_ceiling,
    ``lem_sandwiched_chi2_mobius_bound,
    ``phiFun_ge_one_add_third,
    ``hasDerivAt_phiFun,
    ``phiQuad_antitone,
    ``lem_sandwiched_chi2_E_convex,
    ``lem_sandwiched_chi2_master_mobius,
    -- Theorem 3
    ``thm_one_sided_K_norm_bound,
    ``thm_one_sided_coupled_steering,
    ``thm_one_sided_steering_S_bound,
    ``thm_one_sided_row_P_bound,
    ``gPinch_one_le,
    ``thm_one_sided_moderate_small_v,
    ``thm_one_sided_cubic_stability,
    ``thm_one_sided_stability_three_fifths,
    ``thm_one_sided_four_input_npt_witness,
    -- Theorem 4
    ``tauEntropy_zero,
    ``pureState_transposeOutput_blockPositive,
    ``tauEntropy_hasDerivAt_zero,
    ``oneSidedBarrier_spectrum,
    ``thm_barrier_one_sided_matrix,
    ``thm_barrier_one_sided_sharpness,
    ``thm_barrier_rational_states,
    ``thm_barrier_rank3_onset_strictAnti,
    ``thm_barrier_cp_saturation,
    ``thm_barrier_cp_excludes,
    -- Lemma 4
    ``lem_pencil_antipodal_algebra,
    ``lem_pencil_avg_lower_bound,
    ``lem_pencil_polar_ftc,
    -- Theorem 5
    ``thm_pencil_mobius_integral_le,
    ``thm_pencil_spectral_floor_from_two_bounds,
    ``thm_pencil_constants_and_floors,
    ``fNat_le_tangent,
    ``fTangent_le_tangent,
    ``thm_pencil_ky_fan_mismatch,
    ``thm_pencil_small_P_check,
    -- Corollary 1
    ``bNat_strictAntiOn,
    ``bBits_le_iff_radius_le,
    ``cor_two_kraus_part1,
    ``cor_two_kraus_thresholds
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
