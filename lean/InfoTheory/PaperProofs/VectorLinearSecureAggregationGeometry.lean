import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.DiscreteRates
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.AffineSchemes
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Punctured
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.KRatio
import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hamming
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.KChoice
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcClassification
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SquareLocus
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SmallPrimes
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Ternary
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.TraceCode
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.LineBezout
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.RMCode
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FourUsers
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.CubicFrame
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MixedExact
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MixedBase
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ShortSeven
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Cyclic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFree
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.PrimeSections
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.AffineCode
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.RateCount
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SixClass
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ArcConic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Characteristic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.PrimePair
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.TwoConics
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MonomialArcs
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hyperplanes
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.RationalArc
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Balanced
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Caps
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.PairedBasis
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FiberRank
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ScalarExtension
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.MovingLines
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Kakeya
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Indicator
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Quadric
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ThreeUsers
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Delta4Cert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Collapse
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SumDiff
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryKSet
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZCert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZPoly
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarksCert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZ
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZU3
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarksB
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SyzygyPencils
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SyzygyPencilsB

/-!
# Vector-Linear Secure Aggregation Geometry — Lean 4 Verification Entry Module

Imports the support modules for the manuscript
and runs a compile-time `collectAxioms` guard verifying that every exported paper declaration
depends only on the standard Lean axioms `#[propext, Classical.choice, Quot.sound]`.
-/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let decls : Array Name := #[
    -- Proposition 1 (Foundations)
    ``prop_foundations_a_ind,
    ``H_set_rational_convex,
    ``Discrete.individual, ``Discrete.joint, ``Discrete.fixed,
    ``Punctured.two_values, ``Punctured.binary_scalar, ``Punctured.binary_line,
    ``AffineSchemes.operational, ``AffineSchemes.card, ``Punctured.basis, ``Punctured.no_security,
    ``KChoice.ratio, ``KChoice.operational,
    ``closure_H_set_compact,
    ``closure_H_set_convex,
    ``detSection_asymptotic_fixed_length,
    ``prop_foundations_a_joint,
    ``prop_foundations_a_fix,
    ``prop_foundations_b_section,
    ``prop_foundations_b_hull,
    ``prop_foundations_b,
    ``prop_foundations_c_H_set,
    ``prop_foundations_c,
    ``prop_foundations_d_pencil,
    ``single_pencil,
    ``R_lin_structure,
    ``prop_foundations_d_primal_dual,
    ``prop_foundations_e_i,
    ``prop_foundations_e_ii,
    -- Theorem 1 (Collapse) & Appendix Lemma 1 (Padding)
    ``thm_collapse_a_i,
    ``Quadratics.realize,
    ``Quadratics.sharp,
    ``thm_collapse_d0,
    ``thm_collapse_a_ii_d1,
    ``thm_collapse_b_ii,
    ``thm_collapse_b_iii,
    ``thm_collapse_b_iv_N1,
    ``thm_collapse_b_iv_N2,
    ``thm_collapse_b_v,
    ``lem_padding_slack,
    ``lem_padding,
    -- Theorem 2 (Binary MSZ)
    ``binary_msz,
    ``thm_binary_msz_a_rm_star,
    ``thm_binary_msz_b_linear,
    ``thm_binary_msz_b_le6,
    ``thm_binary_msz_c_shannon_section,
    ``thm_binary_msz_c_ingleton,
    ``Hamming.unrestricted,
    -- Theorem 3(a)–(b) (Binary Benchmarks)
    ``thm_binary_benchmarks_a,
    ``thm_binary_benchmarks_b_L1_Nle3,
    ``thm_binary_benchmarks_b_L2_N1,
    ``thm_binary_benchmarks_b_bilinear_trace,
    -- Theorem 3(c), quadric rates for the stated kernel and trace functional
    ``Quadric.thm_binary_benchmarks_c_quadric,
    ``Quadric.witness,
    ``TraceCode.family,
    ``code_instance,
    ``prescribed_instance,
    ``Hyperplanes.collapse,
    ``Hyperplanes.small,
    -- Theorem 7, three-user classification and Kakeya identity
    ``ThreeUsers.thm_linear,
    ``ThreeUsers.frobenius_section,
    ``ThreeUsers.even_section,
    ``ThreeUsers.thm_nonprime,
    ``ThreeUsers.indicator_rates,
    ``ThreeUsers.thm_strict,
    ``ThreeUsers.thm_field,
    ``ThreeUsers.four_half,
    ``ThreeUsers.other_dimensions, ``ThreeUsers.duplicate, ``ThreeUsers.generic,
    ``ThreeUsers.prime_sections, ``Kakeya.affine,
    ``Kakeya.thm_kakeya,
    ``thm_hankel_section,
    ``moment_bound,
    ``thm_rnc,
    ``UniformInstance.realize,
    ``UniformInstance.prime_pair,
    ``IntegerPair.jump, ``ConicModel.split_image, ``ConicModel.split_single,
    ``ConicModel.arc_conic,
    ``TwoGraphs.construct, ``TwoGraphs.totals, ``TwoGraphs.interval,
    ``TwoGraphs.sum_count_rates, ``TwoGraphs.symmetric_count_rates,
    ``ConicModel.five_points, ``ConicModel.six_class,
    -- Theorem 4 (Syzygy Pencils & Rational-Curve Root Counting)
    ``thm_syzygy_a,
    ``thm_syzygy_b,
    ``thm_syzygy_c_conic_split,
    ``thm_syzygy_c_conic_odd,
    ``thm_syzygy_c_cubic,
    ``thm_syzygy_d_dim,
    ``thm_syzygy_d_pencil,
    ``MovingLines.dimension,
    ``MovingLines.determinant,
    ``MovingLines.normalized,
    ``MovingLines.dimension_geom,
    ``MovingLines.determinant_geom,
    ``MovingLines.rank_le_lift,
    ``MovingLines.thm_syzygy_d,
    ``MovingLines.projected_bezout,
    ``MovingLines.projected_order,
    ``MovingLines.geometric_orders,
    ``MovingLines.rational_bezout,
    ``MovingLines.birational_pencil,
    ``ArcBounds.rational_curve,
    ``ArcBounds.bertini,
    ``Jets.bezout,
    ``Jets.curve,
    ``Jets.seven_exists,
    ``Jets.smooth_rates,
    ``Jets.free_seven,
    ``Jets.free_seven_exact,
    ``Jets.missing,
    ``Jets.mixed_eight_bound,
    ``Jets.very_general,
    ``ConicModel.mixed_seven_bound,
    ``MonomialArcs.square_size,
    ``ArcBounds.six_rates,
    ``ArcBounds.seven_rates,
    ``ArcBounds.eight_rates,
    ``ArcBounds.eight_cap,
    ``ArcBounds.six_levels,
    ``ArcBounds.exact_levels, ``ConicModel.free_rates,
    ``Cubic.double_pencil, ``ConicModel.mixed_cap, ``ConicModel.mixed_seven_exact,
    ``ConicModel.mixed_base, ``ConicModel.mixed_base_exact, ``ConicModel.mixed_eight_exact,
    ``ArcBounds.cubic_rates,
    ``ArcBounds.conic_inside,
    ``ArcBounds.conic_outside,
    ``ArcBounds.conic_single,
    ``ArcBounds.six_exact,
    ``ArcBounds.seven_exact,
    ``ArcBounds.eight_exact,
    ``ArcBounds.mixed_seven,
    ``ArcBounds.mixed_eight,
    ``ArcBounds.seven_cap,
    ``ArcBounds.through_base,
    ``ArcBounds.sum_many,
    ``ArcBounds.symmetric_many,
    -- Theorem 8 (Sum-Difference & Non-Binary Subfield / Prime-Field Sections)
    ``thm_sumdiff_a,
    ``Harmonic.rates,
    ``Harmonic.cyclic,
    ``Harmonic.ternary_kakeya,
    ``Harmonic.nineteen,
    ``Harmonic.one_thirty_one,
    ``Harmonic.one_thirty_nine,
    ``thm_sumdiff_b_section,
    ``thm_sumdiff_b_dkss_beat,
    ``thm_sumdiff_c_p19,
    ``thm_sumdiff_c_p131,
    ``thm_sumdiff_c_p139,
    -- Theorem 9 (Binary k-Set Benchmarks & Asymptotics)
    ``thm_binary_kset_benchmarks,
    ``kset_rates,
    ``kset_VLSAInstance_exists,
    ``KChoice.bounds,
    ``thm_binary_kset_asymptotic
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
