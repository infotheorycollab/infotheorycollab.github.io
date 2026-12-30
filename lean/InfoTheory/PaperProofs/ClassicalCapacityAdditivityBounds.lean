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

/-!
# Classical Capacity Additivity Bounds for Qubit-Output Quantum Channels

Entry-point verification module for the manuscript
*Bloch-Radius Hierarchy, Steering-Ellipsoid Barrier, and Stinespring-Pencil Additivity Bounds
for Qubit-Output Quantum Channels*.

## Paper-to-Lean Map

- **Proposition 1** (Support restriction & Choi rank `≥ r + 1`):
  `prop_support_minOut_ge_max`, `prop_support_pure_output_additive`,
  `prop_support_restriction_gap`, `prop_support_choi_rank_ge_succ`
  (with `GourRoyEFMonotonicity` as explicit cited input).
- **Lemma 1** (Rescaled block-positivity & directional covariance):
  `lem_steering_blockPositive_iff_ellipsoid`, `lem_steering_directional_covariance`.
- **Theorem 1** (Sharp Choi-spectrum bounds, off-center 7-outcome EB box, `R ≤ 1/3` strong
  additivity, and depolarizing sharpness):
  `thm_eb_box_choi_bounds`, `thm_eb_box_choi_ppt_of_third`, `thm_eb_box_off_center`,
  `thm_eb_box_ball`, `thm_eb_box_radius_third_strong_additivity`, `thm_eb_box_depol_sharpness`,
  plus `InfoTheory.PaperProofs.QubitOutputEntanglementBreaking.measurePrepare_of_small_adjPauli`
  (with `ShorEBAdditivity` as explicit cited input).
- **Theorem 2** (Depolarizing shrinkage `Q`, spectral slack, exact PPT boundary, and
  irreducibly `SU(2)`-covariant strong additivity):
  `thm_spin_depol_gap_bound`, `thm_spin_spectral_slack`, `thm_spin_depol_scaling`,
  `qubit_partial_transpose_reduction`, `qubit_ppt_iff_choi_upper`, `thm_spin_ppt_boundary`,
  `spinRaisingMat_rank_ge`, `thm_spin_su2_covariant_spectrum`
  (with `KingDepolAdditivity`, `ShorEBAdditivity`, `HorodeckiTwoQubitDuality` as cited inputs).
- **Lemma 2** (Sharp block-pinching entropy bound):
  `lem_pinching_scalar_sharpness`, `lem_pinching_integral_rep`, `gPinch_anti_right`,
  `lem_pinching_pointwise_series_le`, `lem_pinching_scalar_antideriv`
  (with `BeigiInterpolation` as explicit cited input, non-vacuity verified by
  `beigiInterpolation_k_one`).
- **Lemma 3** (Sandwiched-`χ²` polytope ceiling & Möbius convexity):
  `lem_sandwiched_chi2_ceiling`, `lem_sandwiched_chi2_mobius_bound`, `phiFun_ge_one_add_third`,
  `phiQuad_antitone`, `lem_sandwiched_chi2_E_convex`, `lem_sandwiched_chi2_master_mobius`
  (with `SandwichedRenyiBound` as explicit cited input).
- **Theorem 3** (One-sided `R ≤ 1/2` threshold, computer-free `R ≤ 3/5` cubic stability,
  and four-input NPT witness):
  `thm_one_sided_K_norm_bound`, `thm_one_sided_coupled_steering`,
  `thm_one_sided_steering_S_bound`, `thm_one_sided_row_P_bound`, `gPinch_one_le`,
  `thm_one_sided_moderate_small_v`, `thm_one_sided_cubic_stability`,
  `thm_one_sided_stability_three_fifths`, `thm_one_sided_four_input_npt_witness`.
- **Theorem 4** (One-sided BP sharpness at `R = 1/2`, rational barrier states at `R = 13/20`,
  and CP saturation bound):
  `tauEntropy_zero`, `pureState_transposeOutput_blockPositive`, `tauEntropy_hasDerivAt_zero`,
  `thm_barrier_one_sided_sharpness`, `thm_barrier_rational_states`,
  `thm_barrier_cp_saturation`, `thm_barrier_cp_excludes`.
- **Lemma 4** (Stinespring-pencil curvature integral & antipodal `d(m) = 1/8` bound):
  `lem_pencil_antipodal_algebra`, `lem_pencil_avg_lower_bound`, `lem_pencil_polar_ftc`.
- **Theorem 5** (Universal entangled-vector/spectral floors & symmetric additivity up to
  `√(3/7)`):
  `thm_pencil_mobius_integral_le`, `thm_pencil_spectral_floor_from_two_bounds`,
  `thm_pencil_constants_and_floors`, `fNat_le_tangent`, `fTangent_le_tangent`,
  `thm_pencil_ky_fan_mismatch`, `thm_pencil_small_P_check`
  (with `HorodeckiTwoQubitDuality` as explicit cited input, non-vacuity verified by
  `horodecki_pure_instance`).
- **Corollary 1** (Two-Kraus-operator entropic thresholds):
  `bNat_strictAntiOn`, `bBits_le_iff_radius_le`, `cor_two_kraus_thresholds`
  (with `KMNRComplementarity` as explicit cited input).
-/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name := #[
    -- Basic & promoted partial-transpose reduction
    ``qubit_partial_transpose_reduction,
    ``qubit_ppt_iff_choi_upper,
    ``qubitFromBloch_posSemidef_iff,
    -- CitedInputs non-vacuity
    ``beigiInterpolation_k_one,
    ``horodecki_pure_instance,
    -- Proposition 1
    ``prop_support_minOut_ge_max,
    ``prop_support_pure_output_additive,
    ``prop_support_restriction_gap,
    ``stinespringOutput_det_eq_zero_of_dep,
    ``prop_support_choi_rank_ge_succ,
    -- Lemma 1
    ``twoQubitFromParams_expect,
    ``lem_steering_blockPositive_iff_ellipsoid,
    ``lem_steering_directional_covariance,
    -- Theorem 1
    ``InfoTheory.PaperProofs.QubitOutputEntanglementBreaking.measurePrepare_of_small_adjPauli,
    ``unnormChoiMat_quadForm_eq,
    ``thm_eb_box_choi_bounds,
    ``thm_eb_box_choi_ppt_of_third,
    ``thm_eb_box_off_center,
    ``thm_eb_box_ball,
    ``thm_eb_box_radius_third_strong_additivity,
    ``thm_eb_box_depol_sharpness,
    -- Theorem 2
    ``thm_spin_depol_gap_bound,
    ``thm_spin_spectral_slack,
    ``thm_spin_depol_scaling,
    ``thm_spin_ppt_boundary,
    ``spinRaisingMat_rank_ge,
    ``thm_spin_su2_covariant_spectrum,
    -- Lemma 2
    ``lem_pinching_scalar_sharpness,
    ``lem_pinching_integral_rep,
    ``gPinch_anti_right,
    ``lem_pinching_pointwise_series_le,
    ``lem_pinching_scalar_antideriv,
    -- Lemma 3
    ``lem_sandwiched_chi2_ceiling,
    ``lem_sandwiched_chi2_mobius_bound,
    ``phiFun_ge_one_add_third,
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
    ``thm_barrier_one_sided_sharpness,
    ``thm_barrier_rational_states,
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
    ``cor_two_kraus_thresholds
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
