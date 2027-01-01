import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.Variance
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ThreeUniform
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.FamilyModel
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ReadLaw
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.RankHessian
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.TypeTwo
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceModel
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceMobiusAndProj
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.PropProjResidual
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ExactA3
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.FourDimUpper
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.FourDimLower
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.PoissonAllK
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SymmetricPeelingMap
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.MultiTypeSeparation

/-!
# Random-Access Expectation in DNA Storage: Bounds and Peeling/MAP Separation

Guarded entry module for `paper/dna-random-access-sharp-bounds/main.tex`
(partial proofs only. See the paper review for open obligations and the zero-float
numerical certificates in `paper/dna-random-access-sharp-bounds/code/verify_paper.py`):

- **Lemma 1 (`lem:pi4-unrestricted`):**
  `lem_pi4_taylor_remainder`, `lem_pi4_constant_bound`,
  `lem_pi4_empty_span_baseline`, `lem_pi4_basis_cs`
- **Lemma 2 (`lem:type2-amgm`):**
  `lem_type2_amgm`, `psi_eq_printed`
- **Theorem 1 (`thm:A3`):**
  `exists_root_P_A3`, `A3_stationarity_eqs`, `A3_stationarity_p`,
  `h3_tangent_lower`, `thm_A3_global_stability`
- **Theorem 2 (`thm:A4-upper`):**
  `thm_A4_upper_part1_mobius`, `k4Profile_dim_counts`, `k4Profile_line_counts`,
  `thm_A4_upper_G1_elimination`, `thm_A4_upper_part3_cert`
- **Theorem 3 (`thm:A4-lower`):**
  `thm_A4_lower_part1_SV`, `thm_A4_lower_part1_sum`,
  `thm_A4_lower_pmax_cutoff`, `thm_A4_lower_class2_K2`, `thm_A4_lower_class2_K1_K0`,
  `thm_A4_lower_cubic_cs`, `thm_A4_lower_type2_shortfall`,
  `thm_A4_lower_planeII_half_bound`, `thm_A4_lower_affine_S_relaxation`
- **Proposition 1 (`prop:proj-residual`):**
  `prop_proj_residual_part1_event`, `prop_proj_residual_part1_innovation`,
  `prop_proj_residual_part1_mobius`, `prop_proj_residual_part2_lower`,
  `prop_proj_residual_part2_A2`, `prop_proj_residual_part3_identity`
- **Theorem 4 (`thm:all-k`):**
  `Variance.family_variance`, `Variance.strict_variance`, `Variance.variance_limit`,
  `thm_allk_ortho_split_pointwise`, `thm_allk_exp_mono`,
  `thm_allk_three_piece_moments`, `thm_allk_cauchy_schwarz_reduction`
- **Theorem 5 (`thm:sym-peel-map`):**
  `thm_sym_peel_pointwise_dual`, `thm_sym_peel_lower_assembly`,
  `thm_sym_map_jump_pointwise`, `thm_sym_map_chord_cs`,
  `thm_sym_map_titu_three`, `thm_sym_map_chebyshev_monotone`,
  `thm_sym_map_lower_assembly`
- **Theorem 6 (`thm:multitype`):**
  `thm_multitype_monomial_supermodular`, `thm_multitype_topkis_step`,
  `thm_multitype_excess_pointwise`, `thm_multitype_excess_mono`,
  `thm_multitype_jump_flux_bound`, `thm_multitype_vandermonde_deg_ge3`,
  `thm_multitype_separation_contradiction`
- **Proposition 2 (`prop:trigger`):**
  `prop_trigger_part1_balanced`, `prop_trigger_part2_kkt_and_ideal`
-/

open Lean InfoTheory.PaperProofs.DnaRandomAccessSharpBounds in
run_cmd do
  for result in [
      -- Finite product probabilities, quotient conditioning and actual Poisson integrals
      ``wordMass_cumulative, ``stateMass_hasSum, ``wordMass_event_hasSum,
      ``expTau_read_law, ``expTauProj_read_law, ``event_on_arrival_clock,
      ``condState_hasSum, ``projected_read_law, ``residual_projection_average,
      ``prop_proj_residual_part3_limit, ``poisson_read_integral, ``occTime_continuous,
      ``projection_continuous, ``visitMass_exit, ``visitMass_rank, ``innovation_expectation,
      -- Matrix-level iid laws and dimension-changing projection comparison
      ``family_occupation, ``familyMean_eq, ``familyAvg_eq, ``remove_zeros,
      ``projected_family_mean, ``erase_keepRate, ``projectedAverage_eq, ``family_projection_limit,
      -- Lemma 1 (lem:pi4-unrestricted)
      ``rank_integral_identity, ``rankSurface_smooth, ``rankSurface_concave,
      ``deficit_integral, ``codeRemainder_lower, ``interpolation_main,
      ``family_interpolation, ``family_pi4_lower,
      ``spanLaw_unique, ``spanLaw_activity, ``spanLaw_nonneg,
      ``spanLaw_derivative, ``spanMean_derivative, ``rank_generator_gram,
      ``rank_hessian, ``rank_hessian_nonpos, ``rank_segment_second,
      ``rankRemainder_nonneg, ``poisson_rank_taylor,
      ``lem_pi4_taylor_remainder,
      ``lem_pi4_constant_bound,
      ``lem_pi4_empty_span_baseline,
      ``lem_pi4_basis_cs,
      -- Lemma 2 (lem:type2-amgm)
      ``lem_type2_amgm,
      ``psi_eq_printed,
      -- Theorem 1 (thm:A3)
      ``exists_root_P_A3,
      ``A3_stationarity_eqs,
      ``A3_stationarity_p,
      ``h3_tangent_lower,
      ``thm_A3_global_stability,
      ``Three.profile_lower, ``Three.projective_stability, ``Three.family_stability,
      ``Three.symmetric_read, ``Three.realize, ``Three.rounded, ``Three.expansion,
      ``Three.achievability, ``Three.rate, ``Three.exact_infimum, ``Three.equal_optima,
      ``Three.penalties, ``Three.stability_limit,
      -- Theorem 2 (thm:A4-upper)
      ``thm_A4_upper_part1_mobius,
      ``k4Profile_dim_counts,
      ``k4Profile_line_counts,
      ``thm_A4_upper_G1_elimination,
      ``thm_A4_upper_part3_cert,
      -- Theorem 3 (thm:A4-lower)
      ``thm_A4_lower_part1_SV,
      ``thm_A4_lower_part1_sum,
      ``thm_A4_lower_pmax_cutoff,
      ``thm_A4_lower_class2_K2,
      ``thm_A4_lower_class2_K1_K0,
      ``thm_A4_lower_cubic_cs,
      ``thm_A4_lower_type2_shortfall,
      ``thm_A4_lower_planeII_half_bound,
      ``thm_A4_lower_affine_S_relaxation,
      -- Proposition 1 (prop:proj-residual)
      ``prop_proj_residual_part1_event,
      ``prop_proj_residual_part1_innovation,
      ``prop_proj_residual_part1_mobius,
      ``prop_proj_residual_part2_lower,
      ``prop_proj_residual_part2_A2,
      ``prop_proj_residual_part3_identity,
      -- Theorem 4 (thm:all-k)
      ``spanLaw_sum_sources, ``spanLaw_zero_source, ``axisProjection_deriv,
      ``axisProjection_self, ``axisProjection_lower, ``axis_contains,
      ``axis_outside_PGF, ``axisProjection_eq, ``zero_coded_bound,
      ``Variance.rescale, ``Variance.variance_rescale, ``Variance.raw_bound,
      ``Variance.finite_variance, ``Variance.family_variance,
      ``Variance.floorCost_antitone, ``Variance.floorCost_pos,
      ``Variance.envelope_integrable, ``Variance.strict_variance, ``Variance.variance_limit,
      ``thm_allk_ortho_split_pointwise,
      ``thm_allk_exp_mono,
      ``thm_allk_three_piece_moments,
      ``thm_allk_cauchy_schwarz_reduction,
      -- Theorem 5 (thm:sym-peel-map)
      ``thm_sym_peel_pointwise_dual,
      ``thm_sym_peel_lower_assembly,
      ``thm_sym_map_jump_pointwise,
      ``thm_sym_map_chord_cs,
      ``thm_sym_map_titu_three,
      ``thm_sym_map_chebyshev_monotone,
      ``thm_sym_map_lower_assembly,
      -- Theorem 6 (thm:multitype)
      ``thm_multitype_monomial_supermodular,
      ``thm_multitype_topkis_step,
      ``thm_multitype_excess_pointwise,
      ``thm_multitype_excess_mono,
      ``thm_multitype_jump_flux_bound,
      ``thm_multitype_vandermonde_deg_ge3,
      ``thm_multitype_separation_contradiction,
      -- Proposition 2 (prop:trigger)
      ``prop_trigger_part1_balanced,
      ``prop_trigger_part2_kkt_and_ideal] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
