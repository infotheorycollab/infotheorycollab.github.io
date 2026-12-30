/-
Copyright (c) 2026 Greg Kohneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.Defs
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.GeomChar
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.RecipInterp
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.Dim3Bounds
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubic
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubicTangent
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubicExtension
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.Char2Family

/-!
# Reciprocal-Product Interpolation Bounds and Twisted-Cubic Projection Obstructions for Third-Order MDS Codes

This top-level module re-exports all analytical theorems formalized for the note
*Reciprocal-Product Interpolation Bounds and Twisted-Cubic Projection Obstructions for
Third-Order MDS Codes*:

- **Core definitions** (`HigherOrderMds3BoundsSupport.Defs`):
  `IsMds`, `IsMds3`, `qStar`, `bracket`, `colSpan`, `genericColSpan`.
- **Lemma 1** (`HigherOrderMds3BoundsSupport.GeomChar`):
  `mds3_implies_mds`, `generic_triple_inter_zero`, `mds3_ratios_ne_zero`,
  `mds3_ratios_injective`, `mds3_field_size_ge_binom_add_one`,
  `mds3_k3_iff_arc_no_concurrent_secants`.
- **Theorem 1** (`HigherOrderMds3BoundsSupport.RecipInterp`):
  `thm1_general_k_interp`, `thm1_general_k_bounds`, `thm1_prime_field_bounds`,
  `thm1_no_7_4_11`, `thm1_no_13_4_167`, `thm1_no_24_4_1543`.
- **Theorem 2** (`HigherOrderMds3BoundsSupport.Dim3Bounds`):
  `thm2_odd_interp`, `thm2_even_interp`, `thm2_arithmetic_sharpness_13_64`,
  `thm2_arithmetic_boundary_5_4`, `hilbert_curve_formula`, `thm2_dim3_bounds`,
  `thm2_no_6_3_7`, `thm2_no_7_3_11`, `thm2_no_8_3_16`, `thm2_no_8_3_17`, `thm2_no_9_3_23`.
- **Theorem 3** (`HigherOrderMds3BoundsSupport.TwistedCubic`):
  `sym3Action_det`, `sym3Action_mulVec`, `sym3Action_twistedCubic`,
  `thm3_rational_chord`, `thm3_imaginary_chord`, `thm3_rational_tangent`,
  `thm3_odd_conjugate_tangent`, `thm3_quadratic_ext_quartic_lower_bound`.
  `TwistedCubicTangent` and `TwistedCubicExtension` supply the geometric
  tangent statements and the common-extension statements for projections
  defined over the original field of the center.
- **Theorem 4** (`HigherOrderMds3BoundsSupport.Char2Family`):
  `exists_good_z_char2`, `thm4_quadratic_ext_density_bound`,
  `thm4_full_family_q2`, `thm4_full_family_q4`, `thm4_full_family_ge8`.
-/

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

run_cmd do
  for result in #[
      -- Lemma 1 (GeomChar)
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.mds3_implies_mds,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.generic_triple_inter_zero,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.mds3_ratios_ne_zero,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.mds3_ratios_injective,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.mds3_field_size_ge_binom_add_one,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.mds3_k3_iff_arc_no_concurrent_secants,
      -- Theorem 1 (RecipInterp)
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_general_k_interp,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_general_k_bounds,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_prime_field_bounds,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_no_7_4_11,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_no_13_4_167,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm1_no_24_4_1543,
      -- Theorem 2 (Dim3Bounds)
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_odd_interp,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_even_interp,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_arithmetic_sharpness_13_64,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_arithmetic_boundary_5_4,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.hilbert_curve_formula,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_dim3_bounds,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_no_6_3_7,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_no_7_3_11,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_no_8_3_16,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_no_8_3_17,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm2_no_9_3_23,
      -- Theorem 3 (TwistedCubic)
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.sym3Action_det,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.sym3Action_mulVec,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.sym3Action_twistedCubic,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_rational_chord,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_imaginary_chord,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_rational_tangent,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_odd_conjugate_tangent,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_quadratic_ext_quartic_lower_bound,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.sym3Action_tangent_normal_form,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_rational_tangent_geometric,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.isProjectedMds3_map,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_imaginary_chord_over_extension,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm3_odd_conjugate_tangent_over_extension,
      -- Theorem 4 (Char2Family)
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.exists_good_z_char2,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm4_quadratic_ext_density_bound,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm4_full_family_q2,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm4_full_family_q4,
      ``InfoTheory.PaperProofs.HigherOrderMds3Bounds.thm4_full_family_ge8
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
