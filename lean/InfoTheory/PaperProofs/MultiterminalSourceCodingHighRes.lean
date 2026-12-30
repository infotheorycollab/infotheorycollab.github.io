import Lean
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.Definitions
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.EntropyHelpers
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.PosteriorMean
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.FanoSlack
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.HiResBT
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.OuterBlindness
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.OuterBlindnessFlag
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MomentInequality
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateExact
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateBranches
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateLocalMin
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateCurve
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRatePrimal
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRatePhaseBridge
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MultiLetterRegion
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MglConverse
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MglSharpness
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.GlobalUniformGap

/-!
# Lean 4 proofs for Berger–Tung Asymptotics and Outer-Bound Gaps for Doubly Symmetric Binary Sources

The entry guard checks the listed declarations for standard axioms. The manuscript's review
ledger records the coverage of each numbered statement.

- **Lemma 1** (`lem:posterior-mean`): `bt_joint_pmf_sign_factor`, `bt_uv_pmf`, `bt_cond_mean_num`,
  `bt_mutualInfo_U1_U2`, `bt_mutualInfo_X1_U1`, `bt_mutualInfo_X2_U2`, `bt_mutualInfo_X1X2_U1U2`,
  `bt_map_distortion_ge`, `bt_map_distortion_eq`, `posterior_mean_converse`.
- **Lemma 2** (`lem:h-scale`): `h_scale_bound`.
- **Proposition 1** (`prop:no-seed`): the attained single-source minimum, the exact rate half-plane
  for bijective sources, the point-to-point formula for either constant coordinate, and the
  classification and equality of the regions for degenerate binary sources.
- **Theorem 1** (`thm:fano-slack`): `sum_rate_exact_decomposition`, `size_biased_fano_slack_exact`,
  `sum_rate_fano_slack_lower`, `operational_fano_slack_lower`, `operational_slb_converse`.
- **Theorem 2** (`thm:hires-bt`): `hires_bt_upper`, `hires_bt_lower`.
- **Theorem 3** (`thm:outer-blind`): `centralized_rd_exact`, `cw_fano_first_order_blind`,
  `bt_outer_first_order_blind_with_flag`.
- **Corollary 1** (`cor:hires-dichotomy`): `hires_dichotomy`, `hires_operational_liminf`.
- **Theorem 4** (`thm:moment`): `sharp_abs_moment_ineq`, `sharp_abs_moment_attained`.
- **Theorem 5** (`thm:lowrate-exact`): the non-asymptotic bound and leading limit, the
  exact small-distortion-bias curve, and the unique uniform Lagrangian crossing over all
  finite test-channel laws.
- **Theorem 6** (`thm:multiletter`): the Fourier inequality, distortion and deterministic-code
  bounds, the time-sharing closure, and fixed and varying blocklength limits.
- **Theorem 7** (`thm:mgl-converse`): the unique Mrs. Gerber–Fano root, operational converse,
  quartic error bounds, and the minimum ratio of the leading low-rate coefficients.
- **Theorem 8** (`thm:uniform-gap`): `uniform_gap_operational_bridge`, `gammaBits_asymptotics`
  (part (3) peak bound `sup g(p) < 0.4618 < 1/2` is certified numerically in exact rational arithmetic).
-/

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

run_cmd do
  let targets : List Lean.Name := [
    -- Lemma 1 (lem:posterior-mean)
    ``bt_joint_pmf_sign_factor,
    ``bt_uv_pmf,
    ``bt_cond_mean_num,
    ``bt_mutualInfo_U1_U2,
    ``bt_mutualInfo_X1_U1,
    ``bt_mutualInfo_X2_U2,
    ``bt_mutualInfo_X1X2_U1U2,
    ``bt_map_distortion_ge,
    ``bt_map_distortion_eq,
    ``posterior_mean_converse,
    -- Lemma 2 (lem:h-scale)
    ``h_scale_bound,
    -- Proposition 1 (prop:no-seed)
    ``no_degenerate_seed_bijective,
    ``no_degenerate_seed_const_snd,
    ``binary_degenerate_classification,
    ``jointSingleSourceRD_attained,
    ``no_degenerate_seed_bijective_half_plane,
    ``no_degenerate_seed_const_snd_rate_region,
    ``no_degenerate_seed_const_fst_rate_region,
    ``binary_degenerate_no_gap,
    -- Theorem 1 (thm:fano-slack)
    ``sum_rate_exact_decomposition,
    ``size_biased_fano_slack_exact,
    ``sum_rate_fano_slack_lower,
    ``operational_fano_slack_lower,
    ``operational_slb_converse,
    -- Theorem 2 (thm:hires-bt)
    ``hires_bt_upper,
    ``hires_bt_lower,
    -- Theorem 3 (thm:outer-blind) & Corollary 1 (cor:hires-dichotomy)
    ``centralized_rd_exact,
    ``cw_fano_first_order_blind,
    ``bt_outer_first_order_blind,
    ``bt_outer_first_order_blind_with_flag,
    ``hires_dichotomy,
    ``hires_operational_liminf,
    -- Theorem 4 (thm:moment)
    ``sharp_abs_moment_ineq,
    ``sharp_abs_moment_attained,
    -- Theorem 5 (thm:lowrate-exact)
    ``lowrate_finite_bound,
    ``lowrate_exact_limit,
    ``exact_lowrate_bt_curve,
    ``local_lagrangian_phase_boundary,
    ``G2Branch_attained,
    ``twoPtJ_ge_branch_of_small_lam,
    ``twoPtJ_ge_min_branch_uniform,
    ``dsbs_lagrangian_min_branch_uniform,
    ``dsbs_lagrangian_phase_boundary,
    ``dsbs_test_channel_lagrangian_values_eq,
    ``dsbs_test_channel_phase_boundary,
    -- Theorem 6 (thm:multiletter)
    ``multiletter_fourier_obstruction,
    ``multiletter_asymptotic_lower,
    ``btBlock_distortions_le_advantage,
    ``multiletter_distortion_bound,
    ``multiletter_timesharing_bound,
    ``multiletter_symmetric_timesharing_bound,
    ``multiletter_berger_tung_closure_bound,
    ``multiletter_asymptotic_bits,
    ``multiletter_deterministic_code_bound,
    ``multiletter_minimum_bits_asymptotic,
    ``multiletter_berger_tung_minimum_bits_asymptotic,
    ``multiletter_fixed_blocklength_asymptotic,
    -- Theorem 7 (thm:mgl-converse)
    ``mgl_fano_converse,
    ``mglGain_lt_sq_rho_mul,
    ``lowrate_cw_fano_limit,
    ``kappa_lt_kappaOut,
    ``worst_converse_ratio_at_rho_star,
    ``mgl_fano_root_existsUnique,
    ``mgl_fano_converse_unique_root,
    ``mgl_gain_quadratic_error,
    ``mgl_and_linear_fano_quartic,
    ``worst_converse_ratio_minimized_at_rho_star,
    -- Theorem 8 (thm:uniform-gap)
    ``uniform_gap_operational_bridge,
    ``gammaBits_asymptotics
  ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{nm} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
