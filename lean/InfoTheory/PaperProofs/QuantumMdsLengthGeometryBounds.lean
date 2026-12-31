import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.QuantumPrelim
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.CommutingBounds
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.RainsShadowRigidity
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.TernaryOvoids
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.PaleyTensor
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.SpreadsCompletion
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.MooreTangents
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.LinearityRigidity
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.TernaryStabilizer

/-!
# Commuting-Projector, Rains Shadow, and Geometric Length Bounds for Quantum MDS Codes

Guarded entry module for `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Lemma 1 (`lem:qmds_basics`, `QuantumPrelim.lean`)**:
  `qmds_purity`, `qmds_flat_marginal`, `qmds_twirl_proj`, `qmds_rainsA'`,
  `qmds_boundary_A_Q_plus_one`, `quantum_macwilliams`
- **Lemma 2 (`lem:shortening`, `QuantumPrelim.lean`)**:
  `qmds_shortening`, `qmds_poly_recovery`
- **Theorem 1 (`thm:commuting`, `CommutingBounds.lean`)**:
  - Part (a): `d4_boundary_qpm`, `d_ge_5_boundary_povm_steiner`
  - Part (b): `commuting_length_bound_odd_q`, `commuting_length_bound_not_div6`,
    `commuting_length_bound_div6`, `commuting_length_bound_even_not_div3`
  - Part (c): `odd_q_d5_variance_excess_pos`, `odd_q_d5_cycle_packing`
- **Theorem 2 (`thm:shadow`, `RainsShadowRigidity.lean`)**:
  - Part (a): `ame_shadow_eq13`, `ame_Br_bounds`, `formal_shadow_shortening_rec`,
    `rains_shadow_ge_six_all_qmds`, `rains_shadow_le_five_neg`
  - Part (b): `opShadow_qmds_eq_formalShadow`, `opShadow_shortening_eq`,
    `opShadow_haar_single_site_eq`
  - Part (c): `one_site_rigidity_and_isotropy`, `two_site_bell_rigidity_eq`,
    `q3_twosite_pinch_barrier`
  - Part (d): `q3_shadow_exclusions_for_thm3` (finite tables for `q ≤ 5` also certified in
    `code/verify_computations.py`)
- **Proposition 1 (`prop:ovoids`, `TernaryOvoids.lean`)**:
  `klein_to_diag_isometry`, `q53_ovoid_classification`
- **Lemma 3 (`lem:plucker_q3`, `TernaryOvoids.lean`)**:
  `ohall_dependence_even_support`, `ohall_no_weight9_dependence`,
  `oreg_nine_subset_unique_dep_and_paley`
- **Lemma 4 (`lem:p9_tensor`, `PaleyTensor.lean`)**:
  `paley9_self_complementary`, `ten_vertex_paley_dichotomy`,
  `eleven_vertex_paley_obstruction`, `four_tensor_two_graph_constant`
- **Theorem 3 (`thm:q3`, `TernaryStabilizer.lean`)**:
  `q3_d5_n11_stabilizer_impossible`, `ternary_stabilizer_qmds_length_le_10`
- **Theorem 4 (`thm:moore`, `MooreTangents.lean`)**:
  - Part (a): `mooreDet_factorization`, `moore_spread_det_prod`, `coord_free_spread_prod`
  - Part (b): `additive_segre_cocycle_d5`, `additive_segre_symmetric_d5`,
    `additive_mds_segre_d5`, `additive_segre_cocycle_d6`,
    `additive_segre_symmetric_d6`, `additive_mds_segre_d6`
  - Part (c): `trace_symplectic_iff_bivector_sum_zero`, `fq_linear_untrace_symplectic`,
    `plucker_linear_relation`, `offdiag_symplectic_eq`, `complete_spread_sum_zero`,
    `d5_plucker_nonconstant`, `fq_linear_d5_plucker_nonconstant`
- **Theorem 5 (`thm:linearity`, `LinearityRigidity.lean`)**:
  `quadratic_field_triple_bound_two_eq`, `quadratic_field_triple_bound`,
  `desarguesian_quotient_linearity_collapse`, `linearity_collapse_thresholds`
- **Lemma 5 & Lemma 6 (`lem:def1`, `lem:def2`, `SpreadsCompletion.lean`)**:
  `deficiency1_completion_unique`, `d5_unique_tangent`,
  `deficiency2_completion_unique`, `d6_unique_tangent_pair`
-/

open Lean InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds in
run_cmd do
  for result in [
      -- Lemma 1 & Lemma 2 (Preliminaries)
      ``quantum_macwilliams,
      ``qmds_purity,
      ``qmds_flat_marginal,
      ``qmds_twirl_proj,
      ``qmds_rainsA',
      ``qmds_boundary_A_Q_plus_one,
      ``qmds_shortening,
      ``qmds_poly_recovery,
      -- Theorem 1 (Commuting-Projector QMDS Bounds)
      ``d4_boundary_qpm,
      ``d_ge_5_boundary_povm_steiner,
      ``commuting_length_bound_odd_q,
      ``commuting_length_bound_not_div6,
      ``commuting_length_bound_div6,
      ``commuting_length_bound_even_not_div3,
      ``odd_q_d5_variance_excess_pos,
      ``odd_q_d5_cycle_packing,
      -- Theorem 2 (Rains Shadow Threshold & Local-Projection Rigidity)
      ``formalShadow_eq_cast,
      ``formal_shadow_shortening_rec,
      ``ame_shadow_eq13,
      ``ame_Br_bounds,
      ``rains_shadow_ge_six_all_qmds,
      ``rains_shadow_le_five_neg,
      ``opShadow_qmds_eq_formalShadow,
      ``opShadow_shortening_eq,
      ``opShadow_haar_single_site_eq,
      ``one_site_rigidity_and_isotropy,
      ``two_site_bell_rigidity_eq,
      ``q3_twosite_pinch_barrier,
      ``q3_shadow_exclusions_for_thm3,
      -- Proposition 1 & Lemma 3 (Q^+(5, 3) Ovoids & Pl\"ucker Rigidity)
      ``klein_to_diag_isometry,
      ``q53_ovoid_classification,
      ``ohall_dependence_even_support,
      ``ohall_no_weight9_dependence,
      ``oreg_nine_subset_unique_dep_and_paley,
      -- Lemma 4 (10-Vertex Dichotomy & 11-Vertex P(9) Obstruction)
      ``paley9_self_complementary,
      ``ten_vertex_paley_dichotomy,
      ``eleven_vertex_paley_obstruction,
      ``four_tensor_two_graph_constant,
      -- Theorem 3 (Ternary Stabilizer QMDS Conjecture)
      ``q3_d5_n11_stabilizer_impossible,
      ``ternary_stabilizer_qmds_length_le_10,
      -- Theorem 4 (Moore Determinant, Segre Tangents, Symplectic Bivectors)
      ``mooreDet_factorization,
      ``moore_spread_det_prod,
      ``coord_free_spread_prod,
      ``additive_segre_cocycle_d5,
      ``additive_segre_symmetric_d5,
      ``additive_mds_segre_d5,
      ``additive_segre_cocycle_d6,
      ``additive_segre_symmetric_d6,
      ``additive_mds_segre_d6,
      ``offdiag_symplectic_eq,
      ``complete_spread_sum_zero,
      ``d5_plucker_nonconstant,
      ``trace_symplectic_iff_bivector_sum_zero,
      ``fq_linear_untrace_symplectic,
      ``fq_linear_d5_plucker_nonconstant,
      ``plucker_linear_relation,
      -- Theorem 5 (Quadratic Field Triple Lemma & Linearity Collapse)
      ``quadratic_field_triple_bound_two_eq,
      ``quadratic_field_triple_bound,
      ``desarguesian_quotient_linearity_collapse,
      ``linearity_collapse_thresholds,
      -- Lemma 5 & Lemma 6 (Partial Spread Completion & Tangent Spaces)
      ``deficiency1_completion_unique,
      ``d5_unique_tangent,
      ``deficiency2_completion_unique,
      ``d6_unique_tangent_pair] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
