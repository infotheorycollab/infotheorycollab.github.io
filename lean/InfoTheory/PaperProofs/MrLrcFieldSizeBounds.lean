import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.QStar
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Defs
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop1MdsEquiv
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.ProjAvoidance
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm1Multiplicity
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm2DoubleCS
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm3Reductions
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm3AsymptoticsAndDuality
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop2LocalElim
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm4NearLinearR4
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm5LinearLb
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm6ObstructionsMoments
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm7ExactSmallBounds

/-!
# Field Size Bounds for Maximally Recoverable LRCs (Entry Module & Axiom Guard)

Guarded entry module for the Lean 4 formalization of
`paper/mr-lrc-field-size-bounds/main.tex` (satisfying `paper/MANUSCRIPT_STANDARDS.md` §1.6).

## Formalized Results
- **Existence and attainment** (`Existence.lean`, `QStar.lean`): a simultaneous specialization
  of all admissible minors, and minimum-field-size consequences for Theorems 2, 3, 5, 7.
- **Definition 1** (`Defs.lean`): `IsMRLRC`, `IsMRLRC_MDS`, `qStar`, `qStarMDS`.
- **Proposition 1** (`Prop1MdsEquiv.lean`): `prop1a_local_mds_forcing`, `prop1a_qStar_eq_qStarMDS`,
  `prop1b_joint_mds`, `prop1c_sole_exception`, `prop1c_separation_6331`.
- **Lemma 1** (`ProjAvoidance.lean`): `lem1_avoidance`, `lem1_avoidance_div`.
- **Theorem 1** (`Thm1Multiplicity.lean`): `thm1a_subspace_multiplicity`, `thm1b_incidence_system`.
- **Theorem 2** (`Thm2DoubleCS.lean`): `thm2a_double_cs`, `thm2a_double_cs_asymp`,
  `thm2a_double_cs_asymp_qStar`, `thm2b_quotient_proj`, `thm2b_quotient_opt`,
  `thm2b_quotient_opt_asymp`, `thm2b_quotient_opt_uniform_r43`.
- **Theorem 3** (`Thm3Reductions.lean`, `Thm3AsymptoticsAndDuality.lean`):
  `thm3a_group_dropping`, `thm3a_group_dropping_mds`, `thm3a_qStar_ge`, `thm3a_cor_3r_4_1`,
  `thm3a_cor_3r_4_1_asymp`, `thm3b_g3_bound`, `thm3b_g3_bound_asymp`, `thm3b_g3_strict_gains`,
  `thm3c_g2_duality_forward_dual`, `thm3c_g2_code_duality`, `thm3c_g2_duality`,
  `thm3c_qStar_g2_duality`, `thm3c_g2_uniform_asymp`, `thm3c_g2_boundary_h1`,
  `thm3c_g2_boundary_lb`, `thm3c_g2_boundary_ub`, `thm3c_g2_boundary_theta`,
  `mrlrc_linear_lb`, `thm3d_h1_vandermonde_ub`, `thm3d_dichotomy_h_le_2`,
  `thm3d_ggy_exponent_classification`, `thm3d_superlinear_all_h_ge_3`,
  `thm3d_complete_dichotomy`.
- **Proposition 2** (`Prop2LocalElim.lean`): `prop2a_scale_all_ones`, `prop2a_edge_dirs_card`,
  `prop2a_local_elim_iff`, `prop2b_complete_quad_duality`.
- **Theorem 4** (`Thm4NearLinearR4.lean`): `thm4_odd_q_cubic_det`, `thm4_odd_q_embedding`,
  `intervalRep_injective_mod`, `intervalRep_zero_sum_unique`, `thm4_z2_lift_construction`,
  `thm4_near_linear_r4`, `thm4_near_linear_r4_qStar`.
- **Theorem 5** (`Thm5LinearLb.lean`): `thm5a_doubled_linear_lb`, `thm5a_r4_lb`,
  `thm5b_r3_parity_obstruction`, `thm5b_r3_mrlrc_lb`, `matchingCollinearTriples_card_le`,
  `thm5b_m3_le`.
- **Theorem 6 & Appendix A** (`Thm6ObstructionsMoments.lean`): `thm6a_ii_two_torsion_barrier`,
  `thm6a_ii_mrlrc_two_torsion_barrier`, `thm6a_i_abelian_little_o`,
  `thm6a_i_mrlrc_abelian_little_o`, `appA_nine_secant_moments`, `thm6b_cs_moment_exact`,
  `thm6b_leading_q5_coeff`, `thm6b_cs_moment_asymp`.
- **Theorem 7 (analytic LBs)** (`Thm7ExactSmallBounds.lean`): `thm7_analytic_lower_bounds`.
-/

open Lean InfoTheory.PaperProofs.MrLrcFieldSizeBounds in
run_cmd do
  for result in [
      -- Defs
      ``colsNonsingular_iff_isUnit_det,
      ``qStar_le_qStarMDS,
      -- Attainment, unconditional bounds and uniform estimates
      ``exists_mrlrc_large_field,
      ``existsMRLRC_qStar,
      ``thm2a_double_cs_asymp_qStar_unconditional,
      ``thm2b_quotient_opt_asymp_qStar,
      ``thm2b_quotient_opt_uniform_r43_qStar,
      ``thm3a_cor_3r_4_1_asymp_qStar,
      ``thm3b_g3_bound_asymp_qStar,
      ``thm3c_g2_uniform_asymp_qStar,
      ``thm3a_qStar_ge_unconditional,
      ``thm3d_complete_dichotomy_qStar,
      ``thm5a_doubled_linear_lb_qStar,
      ``thm5a_r4_lb_qStar,
      ``thm5b_r3_mrlrc_lb_qStar,
      ``exists_mrlrc_mds_of_two_le_h,
      ``thm3a_qStarMDS_ge,
      ``existsMRLRC_MDS_qStarMDS,
      ``thm3a_cor_chain_qStar,
      ``thm7_analytic_lower_bounds_qStar,
      ``thm3a_cor_2r_3_1_asymp,
      ``thm3d_dichotomy_h_le_2_uniform,
      ``thm6b_polynomial_error,
      ``thm6b_variance_test,
      -- Proposition 1
      ``prop1a_local_mds_forcing,
      ``prop1a_qStar_eq_qStarMDS,
      ``prop1b_joint_mds,
      ``prop1c_sole_exception,
      ``prop1c_separation_6331,
      -- Lemma 1
      ``lem1_avoidance,
      ``lem1_avoidance_div,
      -- Theorem 1
      ``thm1a_subspace_multiplicity,
      ``thm1b_incidence_system,
      -- Theorem 2
      ``thm2a_double_cs,
      ``choose_real_ge_pow,
      ``thm2a_double_cs_asymp,
      ``thm2a_double_cs_asymp_qStar,
      ``thm2b_quotient_proj,
      ``thm2b_quotient_opt,
      ``thm2b_quotient_opt_asymp,
      ``thm2b_quotient_opt_uniform_r43,
      -- Theorem 3
      ``thm3a_group_dropping_code,
      ``thm3a_group_dropping,
      ``thm3a_group_dropping_mds,
      ``thm3a_qStar_ge,
      ``thm3a_cor_3r_4_1,
      ``thm3a_cor_3r_4_1_asymp,
      ``thm3b_g3_bound,
      ``thm3b_g3_bound_asymp,
      ``thm3b_g3_strict_gains,
      ``dualCode_dualCode,
      ``thm3c_g2_duality_forward_dual,
      ``thm3c_g2_duality_forward,
      ``thm3c_g2_code_duality,
      ``thm3c_g2_duality,
      ``thm3c_qStar_g2_duality,
      ``thm3c_g2_uniform_asymp,
      ``thm3c_g2_boundary_h1,
      ``thm3c_g2_boundary_lb,
      ``thm3c_g2_boundary_ub,
      ``thm3c_g2_boundary_theta,
      ``mds_field_size_lb,
      ``mrlrc_linear_lb,
      ``thm3d_h1_vandermonde_ub,
      ``thm3d_dichotomy_h_le_2,
      ``thm3d_ggy_exponent_classification,
      ``thm3d_superlinear_all_h_ge_3,
      ``epsDichotomy_pos,
      ``thm3d_complete_dichotomy,
      -- Proposition 2
      ``prop2a_column_scaling,
      ``prop2a_edge_dirs_disjoint,
      ``prop2a_scale_all_ones,
      ``prop2a_edge_dirs_card,
      ``prop2a_local_elim_iff,
      ``completeQuad_to_affine_points,
      ``prop2b_complete_quad_duality,
      -- Theorem 4
      ``thm4_odd_q_cubic_det,
      ``thm4_odd_q_embedding,
      ``intervalRep_injective_mod,
      ``intervalRep_zero_sum_unique,
      ``thm4_z2_lift_construction,
      ``thm4_near_linear_r4,
      ``thm4_near_linear_r4_qStar,
      -- Theorem 5
      ``thm5a_doubled_linear_lb,
      ``thm5a_r4_lb,
      ``thm5b_r3_parity_obstruction,
      ``thm5b_r3_mrlrc_lb,
      ``matchingCollinearTriples_card_le,
      ``thm5b_m3_le,
      -- Theorem 6 & Appendix A
      ``thm6a_ii_two_torsion_barrier,
      ``thm6a_ii_mrlrc_two_torsion_barrier,
      ``thm6a_i_abelian_little_o,
      ``thm6a_i_mrlrc_abelian_little_o,
      ``appA_nine_secant_moments,
      ``thm6b_cs_moment_exact,
      ``thm6b_leading_q5_coeff,
      ``thm6b_cs_moment_asymp,
      -- Theorem 7 (analytic LBs)
      ``thm7_analytic_lower_bounds
  ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
