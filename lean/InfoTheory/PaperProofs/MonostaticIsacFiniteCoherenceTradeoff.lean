import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.Cone
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.Ibp1D
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.ComplexGaussianLaplace
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.AlgebraicLemmas
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.AnalyticZeroSet
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.GaussInj
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.WishartContraction
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.EulerImmse
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.MatrixGigSandwich
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.HankelMoments
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.SymmetryBreaking
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.TweedieCurvature
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.GaussianPosterior
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.RankDeficientSingularity
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.BlockInverseTrace
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.UnitaryHaar

/-!
# Finite-Coherence CRB–Rate Tradeoffs in Monostatic MIMO ISAC

Guarded Lean 4 entry module for `paper/monostatic-isac-finite-coherence-tradeoff/main.tex`,
with proofs of Lemmas 1–4 and supporting results for the other numbered statements.
The manuscript ledger records the remaining end-to-end obligations.

- **Theorem 1 (`thm:bk`):** `thm_bk_min_crb`, `thm_bk_min_crb_attained`, `thm_bk_mu_pos`,
  `thm_bk_unbounded_contradiction`, `thm_bk_bounded_ball_sep`
- **Proposition 1 (`prop:peak_nonempty`):** `prop_peak_nonempty_laplacian`,
  `prop_peak_strict_omega`
- **Lemma 1 (`lem:cone`):** `cKappa_ge_universal`, `cKappa_le_inner`, `cKappa_attained`,
  `cKappa_antitone`, `cKappa_continuousOn`, `existsUnique_kappaUniv`, `kappaUniv_asymptotic`, `existsUnique_kappa0`,
  `kappa0_ge_kappaUniv`, `kappa0_two`, `kappa0_three`, `kappa0_four`
- **Theorem 2 (`thm:symbreak`):** `thm_symbreak_cone_contradiction`, `thm_symbreak_no_singleton`,
  `thm_symbreak_m2_angles`, `thm_symbreak_kappa_bounds`, `thm_symbreak_multiplier_free_bound`,
  `thm_symbreak_endpoint_divergence`
- **Theorem 3 (`thm:immse`):** `thm_immse_euler`, `slopeB_eq_gamma_form`,
  `thm_immse_slope_bounds`, `thm_immse_right_slope`, `crbExcess_eq_crb_diff`,
  `thm_immse_sqrtM_dominance`, `thm_immse_spectral_escape`
- **Lemma 2 (`lem:1d_ibp`):** `real_gaussian_half_sq_laplace`, `lem_1d_ibp_integral`,
  `laplace_eq_phi1D`, `lem_1d_ibp_complex_gaussian`
- **Theorem 4 (`thm:wishart`):** `rational_contraction_concaveOn`, `schur_q_concaveOn`,
  `wishart_inductive_algebra`, `sherman_morrison_quad_form`, `spectral_laplace_dominance`,
  `wishart_random_jensen`, `neumann_fourth_order_id`, `wishart_sharpness_coeff`,
  `wishart_sharpness_violation`
- **Theorem 5 (`thm:sandwich`):** `hankel_quad_form_pos`, `gig_moment_entropy_algebra`,
  `shifted_gig_integrand_le`, `thm_sandwich_least_shift_reduction`, `rhoTildeY_gt_one`,
  `thm_sandwich_gap_inv_snr`
- **Lemma 3 (`lem:entire_alg`):** `entire_poly_of_norm_bound_1d`, `lem_entire_alg_1d`,
  `lem_entire_alg`
- **Lemma 4 (`lem:gauss_inj`):** `lem_gauss_inj`
- **Lemma 5 (`lem:quad_const`):** `lem_quad_const`, `det_quadratic_pos_eventually`
- **Theorem 6 (`thm:rankdef`) & Remark 1 (`rem:caveats`):** `loewner_young_norm_sq`,
  `thm_rankdef_high_snr_limit`, `thm_rankdef_coupled_buffer_opt`,
  `thm_rankdef_const_buffer_shift_lt`, `thm_rankdef_basic_set_product`,
  `psd_linear_annihilation`, `thm_rankdef_criterion_C2`,
  `thm_rankdef_coupled_buffer_support_dichotomy`, `rem_caveats_zero_excluded_high_noise`
- **Theorem 7 (`thm:tweedie`):** `thm_tweedie_m2_eigenvalues`, `thm_tweedie_post_var_match`,
  `thm_tweedie_strictly_concave_core`, `thm_tweedie_core_unique_diagonal`,
  `thm_tweedie_core_radius_diverges`, `thm_tweedie_analytic_pole_obstruction`,
  `thm_tweedie_curve_det_zero`, `thm_tweedie_comb_3rd_order_algebra`,
  `thm_tweedie_comb_log_harmonics`
-/

open Lean InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff in
run_cmd do
  for result in [
      -- Theorem 1 (thm:bk)
      ``unitaryHaar_map_mul_right,
      ``rightUnitaryOrbit_gram,
      ``exists_unitary_completion,
      ``rightUnitaryOrbit_map_mul,
      ``thm_bk_min_crb,
      ``thm_bk_min_crb_attained,
      ``thm_bk_mu_pos,
      ``thm_bk_unbounded_contradiction,
      ``thm_bk_bounded_ball_sep,
      -- Proposition 1 (prop:peak_nonempty)
      ``prop_peak_nonempty_laplacian,
      ``prop_peak_strict_omega,
      -- Lemma 1 (lem:cone)
      ``cKappa_ge_universal,
      ``cKappa_le_inner,
      ``cKappa_attained,
      ``cKappa_antitone,
      ``cKappa_continuousOn,
      ``existsUnique_kappaUniv,
      ``kappaUniv_asymptotic,
      ``existsUnique_kappa0,
      ``kappa0_ge_kappaUniv,
      ``kappa0_two,
      ``kappa0_three,
      ``kappa0_four,
      -- Theorem 2 (thm:symbreak)
      ``thm_symbreak_cone_contradiction,
      ``thm_symbreak_no_singleton,
      ``thm_symbreak_m2_angles,
      ``thm_symbreak_kappa_bounds,
      ``thm_symbreak_multiplier_free_bound,
      ``thm_symbreak_endpoint_divergence,
      -- Theorem 3 (thm:immse)
      ``thm_immse_euler,
      ``slopeB_eq_gamma_form,
      ``thm_immse_slope_bounds,
      ``thm_immse_right_slope,
      ``crbExcess_eq_crb_diff,
      ``thm_immse_sqrtM_dominance,
      ``thm_immse_spectral_escape,
      -- Lemma 2 (lem:1d_ibp)
      ``real_gaussian_half_sq_laplace,
      ``lem_1d_ibp_integral,
      ``laplace_eq_phi1D,
      ``lem_1d_ibp,
      ``lem_1d_ibp_complex_gaussian,
      ``integral_complex_gaussian_diagonal_laplace,
      -- Theorem 4 (thm:wishart)
      ``rational_contraction_concaveOn,
      ``schur_q_concaveOn,
      ``wishart_inductive_algebra,
      ``sherman_morrison_quad_form,
      ``spectral_laplace_dominance,
      ``integral_complex_gaussian_diagonal_reciprocal_lt,
      ``wishart_random_jensen,
      ``neumann_fourth_order_id,
      ``wishart_sharpness_coeff,
      ``wishart_sharpness_violation,
      -- Theorem 5 (thm:sandwich)
      ``hankel_quad_form_pos,
      ``integral_det_mul_det,
      ``gig_scalar_moment_bessel,
      ``gig_hankel_bessel_det,
      ``shifted_gig_eigenvalue_hankel,
      ``gig_moment_entropy_algebra,
      ``shifted_gig_integrand_le,
      ``thm_sandwich_least_shift_reduction,
      ``rhoTildeY_gt_one,
      ``thm_sandwich_gap_inv_snr,
      -- Lemma 3 (lem:entire_alg)
      ``entire_poly_of_norm_bound_1d,
      ``lem_entire_alg_1d,
      ``lem_entire_alg,
      -- Lemma 4 (lem:gauss_inj)
      ``lem_gauss_inj,
      -- Lemma 5 (lem:quad_const)
      ``lem_quad_const,
      ``det_quadratic_pos_eventually,
      -- Theorem 6 (thm:rankdef) & Remark 1 (rem:caveats)
      ``loewner_young_norm_sq,
      ``thm_rankdef_high_snr_limit,
      ``inverse_trace_block_decoupling,
      ``inverse_trace_block_decoupling_eq_iff,
      ``thm_rankdef_coupled_buffer_opt,
      ``thm_rankdef_const_buffer_shift_lt,
      ``thm_rankdef_basic_set_product,
      ``ae_ne_zero_analytic_pi,
      ``psd_linear_annihilation,
      ``thm_rankdef_criterion_C2,
      ``thm_rankdef_coupled_buffer_support_dichotomy,
      ``rem_caveats_zero_excluded_high_noise,
      -- Theorem 7 (thm:tweedie)
      ``gaussianOutputRatio_eq_density_div_noise,
      ``log_gaussian_output_ratio_directional_curvature,
      ``thm_tweedie_m2_eigenvalues,
      ``thm_tweedie_post_var_match,
      ``thm_tweedie_strictly_concave_core,
      ``thm_tweedie_core_unique_diagonal,
      ``thm_tweedie_core_radius_diverges,
      ``thm_tweedie_analytic_pole_obstruction,
      ``thm_tweedie_curve_det_zero,
      ``thm_tweedie_comb_3rd_order_algebra,
      ``thm_tweedie_comb_log_harmonics] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
