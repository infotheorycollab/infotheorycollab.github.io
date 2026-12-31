import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.SubspaceAnnihilator
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.SeparationAtlas
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Behrend
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.HermitianLoci
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.QuantumPuncturing
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.CssUpperBound
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.HermitianBridge
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.AffineLoci

/-!
# Maximal Lengths of Singleton-Optimal Pure Quantum Locally Recoverable Codes

Guarded entry module for `paper/optimal-pure-quantum-lrc-lengths/main.tex`,
covering all 11 numbered results and Appendices A–B:

- **Proposition 1 (`prop:paired`):**
  `prop_paired_union_bound` (greedy random-rotation union bound yielding `n = Ω(q^(2t + 2/(s-1)))`)
- **Lemma 1 (`lem:puncture`):**
  `lem_puncture_purity_eq`, `lem_puncture_part1`, `polarization_outer_product`,
  `lem_puncture_polarization`
- **Theorem 1 (`thm:pure-upper`):**
  `isolated_block_exceptional_count`, `thm_pure_punctured_packing_bound`,
  `thm_pure_weyl_single_block_lb`, `thm_pure_upper_bound_exponent`,
  `puncturing_strictly_improves_iff`
- **Theorem 2 (`thm:bridge`):**
  `disjoint_blocks_quantum_singleton`, `norm_surjective_fqt`,
  `two_disjoint_bases_gram_balancing`, `vandermonde_depFree_distance`
- **Corollary 1 (`cor:s2`):**
  `cor_s2_poly_depFree` (polynomial-evaluation hypergraph is `(D, δ)`-dependency-free for `s = 2`)
- **Lemma 2 (`lem:annihilator`):**
  `lem_annihilator` (rational annihilator on `ℚ[T]_{≤ t}` for admissible
  configurations with `s_i = i + 1`)
- **Theorem 3 (`thm:s3`):**
  `behrend_sphere_convexity`, `behrend_pigeonhole`, `behrend_set_exists`,
  `delta3_shift_free_c2_ne_c3`, `lem_annihilator`
- **Corollary 2 (`cor:classical-s3`):**
  `disjoint_blocks_classical_singleton`, `vandermonde_depFree_distance`
- **Theorem 4 (`thm:norm1-hermitian`):**
  `norm1_circle_partial_iff_full`, `norm1_circle_no_nonzero_le`, `hilbert90_finite_field`,
  `norm1_circle_hilbert90_even`, `norm1_circle_inter_card_le_two`,
  `bidegree_kk_lshape_span`, `bidegree_bezout_unique`
- **Theorem 5 (`thm:affine`):**
  `affine_line_lagrange_orthogonal`, `affine_lines_inter_le_one`,
  `tao_slice_rank_diag`, `slice_rank_p2_exponent_lt`,
  `phiTilde_bijective_and_sum`, `girth4_maps_to_cornerFree`,
  `cornerFree_tagged_converse`, `random_3coloring_untagged_b3`,
  `moore_girth5_bound`, `pythagorean_34_pair_identity`, `pythagorean_34_disjoint_mod_p`
- **Theorem 6 (`thm:css-sep`):**
  `two_mul_alphaCSS_eq_alphaPure`, `alphaCSS_alt_form`,
  `fractional_kappa_singleton_bound`, `forced_integrality_css`,
  `css_single_block_puncturing_bound`, `css_punctured_syndrome_injection`,
  `css_h_block_packing_bound`, `css_bad_block_count_le`,
  `thm_css_sep_s2`, `thm_css_sep_s3`, `thm_css_sep_even`, `thm_css_sep_odd`
-/

open Lean InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths in
run_cmd do
  for result in [
      -- Proposition 1 (prop:paired-lb)
      ``prop_paired_union_bound,
      ``prop_paired_planted_exists,
      ``prop_paired_both_halves_dist,
      ``prop_paired_greedy_exists,
      -- Lemma 1 (lem:puncture)
      ``lem_puncture_purity_eq,
      ``lem_puncture_part1,
      ``polarization_outer_product,
      ``lem_puncture_polarization,
      ``lem_puncture_tensor_comm,
      -- Theorem 1 (thm:pure-ub)
      ``isolated_block_exceptional_count,
      ``intersection_projector_trace_le,
      ``entropy_deficit_markov,
      ``thm_pure_h_block_packing_on_code,
      ``thm_pure_punctured_packing_bound,
      ``thm_pure_weyl_single_block_lb,
      ``thm_pure_upper_bound_exponent,
      ``puncturing_strictly_improves_iff,
      -- Theorem 2 (thm:bridge) & Corollary 2 (cor:bes-bypass)
      ``disjoint_blocks_quantum_singleton,
      ``disjoint_blocks_classical_singleton,
      ``norm_surjective_fqt,
      ``two_disjoint_bases_gram_balancing,
      ``vandermonde_depFree_distance,
      ``blockVandermondeH_rank,
      ``blockVandermondeH_dist,
      ``blockVandermondeH_local,
      ``blockVandermondeH_selfOrth,
      ``mkHermitianStabilizerQLRC,
      ``mkClassicalLRC,
      ``thm_bridge_monomial_count,
      -- Corollary 1 (cor:s2-poly)
      ``cor_s2_poly_depFree,
      ``cor_s2_bertrand_prime,
      -- Lemma 2 (lem:annihilator)
      ``half_dimension,
      ``annihilator,
      ``lem_annihilator,
      -- Theorem 3 (thm:s3-behrend) & Appendix A (Behrend)
      ``behrend_sphere_convexity,
      ``behrend_pigeonhole,
      ``behrend_set_exists,
      ``delta3_shift_free_c2_ne_c3,
      ``thm_s3_multishift_averaging,
      ``modP_det_ne_zero,
      ``zero_wraparound_lift_3ap,
      ``thm_s3_isDepFree,
      -- Theorem 4 (thm:circles)
      ``norm1_circle_partial_iff_full,
      ``norm1_circle_no_nonzero_le,
      ``hilbert90_finite_field,
      ``norm1_circle_hilbert90_even,
      ``norm1_circle_hilbert90_odd,
      ``norm1_circle_inter_card_le_two,
      ``pair_inter_le_two_isDepFree,
      ``bidegree_kk_lshape_span,
      ``bidegree_bezout_unique,
      -- Theorem 5 (thm:affine) & Appendix B
      ``affine_line_lagrange_orthogonal,
      ``affine_lines_inter_le_one,
      ``pair_inter_le_one_isDepFree,
      ``affine_turan_packing_count,
      ``affine_behrend_no_triangle,
      ``tao_slice_rank_diag,
      ``slice_rank_cp_lt_p,
      ``slice_rank_p2_exponent_lt,
      ``phiTilde_bijective_and_sum,
      ``girth4_maps_to_cornerFree,
      ``cornerFree_tagged_converse,
      ``random_3coloring_untagged_b3,
      ``moore_girth5_bound,
      ``pythagorean_34_pair_identity,
      ``pythagorean_34_disjoint_mod_p,
      -- Theorem 6 (thm:css)
      ``two_mul_alphaCSS_eq_alphaPure,
      ``alphaCSS_alt_form,
      ``fractional_kappa_singleton_bound,
      ``forced_integrality_css,
      ``thm_css_forced_integrality,
      ``thm_css_additive_puncturing_bound,
      ``css_single_block_puncturing_bound,
      ``css_punctured_syndrome_injection,
      ``css_h_block_packing_bound,
      ``css_bad_block_count_le,
      ``thm_css_sep_s2,
      ``thm_css_sep_s3,
      ``thm_css_sep_even,
      ``thm_css_sep_odd
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
