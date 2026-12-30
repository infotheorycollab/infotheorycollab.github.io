import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Defs
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Prelims
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.SchurPoly
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Family
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.MatrixBarriers
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.MatchingBarriers

/-!
# Sharpness and Nullity Barriers for Chowdhury's Inclusion-Determinant Matrices
via Characteristic-p Derivative Minors

Entry module and standard-axiom guard (`propext`, `Classical.choice`, `Quot.sound` only) for
all numbered analytical lemmas, propositions, theorems, corollaries, and Appendix results in
`paper/mds-conjecture-derivative-minors/main.tex`:

- **Section II / Preliminaries**:
  - `no_weight_one_in_colSpace_of_fullSupport` (full-support barrier against weight-1 column vectors)
  - `momentReductionEquiv`, `momentReductionEquiv_fullSupport_iff` (Lemma 1)
  - `linearEquiv_preserves_leftNullity`, `linearEquiv_preserves_fullSupport`,
    `fieldExtension_preserves_leftNullity`, `pgl2_to_affine_nrs` (Lemma 2)
  - `matchingKernel_finrank_eq_of_linearEquiv`, `matchingKernel_finrank_fieldExtension`
- **Section III / Derivative-Minor Schur Polynomial**:
  - `derivSchurPoly_symmetric`, `derivSchurPoly_ne_zero`, `derivSchurPoly_degreeOf_le`,
    `derivSchurPoly_e_zero`, `derivSchurPoly_char_two`
  - `deriv_minor_moment_identity` (Lemma 3)
  - `derivMinorFunc_mem_momentKernel`, `exists_nonzero_derivSchur`,
    `derivMinorSpan_finrank_ge`, `derivMinorSpan_j1_finrank_eq`,
    `exists_fullSupport_momentKernel_large_field` (Proposition 1 & Appendix B)
- **Section IV / Matrix Barriers**:
  - `chowdhuryMatrix_fullRowRank_trivial` (Theorem 1(1))
  - `exists_fullSupport_homog_eq`, `chowdhuryMatrix_interpolation_barrier` (Appendix A & Theorem 1(2))
  - `chowdhuryMatrix_derivMinor_barrier`, `chowdhuryMatrix_derivMinor_fullSupport` (Theorem 1(3))
  - `fullRowRank_iff_char_two`, `fullRowRank_iff_conditional_fan` (Corollary 1)
  - `odd_gap_nonempty_iff`, `odd_gap_fixed_field_obstruction`, `table_gap_exact_rows` (Theorem 2 & Table 2)
- **Section V / Projected Matching System Barriers**:
  - `matchingSystem_derivMinor_mem_ker`, `matchingSystem_fixed_field_obstruction`,
    `matchingSystem_one_point_sharpness_arith` (Theorem 3)
  - `matchingSystem_large_field_fullSupport` (Corollary 2)
-/

open Lean InfoTheory.PaperProofs.MdsConjectureDerivativeMinors in
run_cmd do
  for result in [
      ``no_weight_one_in_colSpace_of_fullSupport,
      ``momentReductionEquiv,
      ``momentReductionEquiv_fullSupport_iff,
      ``linearEquiv_preserves_leftNullity,
      ``linearEquiv_preserves_fullSupport,
      ``fieldExtension_preserves_leftNullity,
      ``pgl2_to_affine_nrs,
      ``det_nrcVec_eq_prod_homogBracket,
      ``isArc_of_isNRS,
      ``matchingKernel_finrank_eq_of_linearEquiv,
      ``matchingKernel_finrank_fieldExtension,
      ``derivSchurPoly_symmetric,
      ``derivSchurPoly_ne_zero,
      ``derivSchurPoly_degreeOf_le,
      ``derivSchurPoly_e_zero,
      ``derivSchurPoly_char_two,
      ``deriv_minor_moment_identity,
      ``derivMinorFunc_mem_momentKernel,
      ``exists_nonzero_derivSchur,
      ``derivMinorSpan_finrank_ge,
      ``derivMinorSpan_j1_finrank_eq,
      ``mvPoly_exists_nonroot,
      ``exists_avoiding_hyperplanes,
      ``exists_fullSupport_momentKernel_large_field,
      ``chowdhuryMatrix_fullRowRank_trivial,
      ``exists_fullSupport_homog_eq,
      ``chowdhuryMatrix_interpolation_barrier,
      ``chowdhuryMatrix_derivMinor_barrier,
      ``chowdhuryMatrix_derivMinor_fullSupport,
      ``fullRowRank_iff_char_two,
      ``fullRowRank_iff_conditional_fan,
      ``odd_gap_nonempty_iff,
      ``odd_gap_fixed_field_obstruction,
      ``table_gap_exact_rows,
      ``matchingSystem_derivMinor_mem_ker,
      ``matchingSystem_fixed_field_obstruction,
      ``matchingSystem_one_point_sharpness_arith,
      ``matchingSystem_large_field_fullSupport
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
