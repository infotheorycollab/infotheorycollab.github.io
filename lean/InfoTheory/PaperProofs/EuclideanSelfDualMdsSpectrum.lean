import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Geometry
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Character
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Full
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Divisors
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Torus
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Chart
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Counting
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Asymptotic
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Schedule
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Moment
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Pairing
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Cuts
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Uniform
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Even
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Signs
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Subspace
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Projective
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Restricted
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Sampling
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Gap
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Serre
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Hankel
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Parabola
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Barriers
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Criterion
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Obstruction
import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Covering

/-! Formalized portions of the Euclidean self-dual MDS spectrum paper.
Lemma 1 and Theorem 5(a) hold over arbitrary finite abelian groups and
arbitrary linear orders, respectively. Also covers the GRS criterion, the
cut expansion and sampling bounds of Lemma 2, prime-field restrictions,
even-order sampling and arbitrary symmetric signing bounds of Lemma 4,
rank obstruction and the subset-sum implications of Theorem 3(a).
Theorem 3(c) includes the exact two-branch inequality, the analytic bound,
a reduction to the finite integer certificate and the large-field exclusion.
Theorem 3(b) starts from a k-dimensional subspace of the bounded-degree
space and constructs its defining functional. Theorem 2 includes unconditional square attainment, arithmetic
comparisons and finite and extended reductions conditional on the split Serre bound.
Lemma 3 requires the nonsquare polynomial character estimate TupleWeil.
Theorem 4 uses TupleWeil and DistinctWeil for the prescribed signs,
existence and relative count of unordered sets. Both estimates follow from
the single external point-count input Cuts.CurveBound by Cuts.split_serre,
Cuts.tuple_weil and Cuts.distinct_weil. The elliptic case uses the Hasse
estimate and an Abel–Jacobi section criterion. The torus equivalence and
the divisor construction (including full length) are unconditional.
Finite searches and short numerical ranges are checked separately. -/

open InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

run_cmd
  for result in #[
      ``Torus.nz, ``Torus.inverse, ``Torus.Orbit.mem,
      ``Torus.Orbit.factor, ``Torus.Orbit.fiber, ``Torus.Orbit.derivative,
      ``Torus.imaginary, ``Torus.coord_map, ``Torus.two_ne,
      ``Torus.difference, ``Torus.Orbit.inj, ``Torus.Orbit.transform,
      ``Torus.minus_power, ``Torus.sign_eq, ``Torus.Orbit.scalar,
      ``Torus.twice, ``Torus.parity, ``Torus.exponent_exists,
      ``Torus.exponent_identity, ``Torus.Orbit.divides, ``Torus.Orbit.reduce,
      ``Torus.Orbit.test, ``Torus.criterion, ``Torus.root_div,
      ``Torus.cosets, ``Torus.one_test, ``Torus.two_test,
      ``Torus.proper_divisor, ``Torus.full_lag, ``Torus.full_orth,
      ``Torus.full_rs, ``Torus.divisor, ``Cuts.split_serre,
      ``Cuts.odd_weil, ``Cuts.population_le, ``Cuts.distinct_weil,
      ``Cuts.paired_all, ``Cuts.tuple_weil, ``elliptic_bound,
      ``Adaptive.Large.lower, ``Adaptive.Large.slack, ``Adaptive.Large.powers,
      ``Adaptive.large_of_log, ``Adaptive.choose_exp, ``Adaptive.Window.positive,
      ``Adaptive.e_bounds, ``Adaptive.Large.length, ``Adaptive.Window.sizes,
      ``Adaptive.Window.factor, ``Adaptive.Window.denominator, ``Adaptive.Window.product_main,
      ``Adaptive.Window.product_sampling, ``Adaptive.Window.log_square, ``Adaptive.Window.log_other,
      ``Adaptive.Window.base, ``Adaptive.exp_eight, ``Adaptive.weighted,
      ``Adaptive.Range.limit, ``Adaptive.Range.len, ``Adaptive.Range.slack,
      ``Adaptive.Range.small, ``Adaptive.Range.window, ``Adaptive.Range.good_base,
      ``Adaptive.Range.good_power, ``Adaptive.bad_sum, ``Adaptive.good_cost,
      ``Adaptive.finite_error, ``Adaptive.uniform_error, ``Adaptive.prescribed,
      ``Adaptive.event, ``Adaptive.prob_count, ``Adaptive.uniform_count,
      ``Cuts.uniform, ``Cuts.move_pair, ``Cuts.tuple_exists,
      ``Cuts.uniform_pair, ``Cuts.pairs_avg, ``Cuts.tuple_avg,
      ``Cuts.chi_sq, ``Cuts.tau_sq, ``Cuts.reverse_chi,
      ``Cuts.sign_sq, ``Cuts.inside, ``Cuts.total,
      ``Cuts.split, ``Cuts.cost_bound, ``Cuts.walsh,
      ``Cuts.complement, ``Cuts.term_bound, ``Cuts.short_nonneg,
      ``Cuts.level_bound, ``Cuts.expected_walsh, ``Cuts.cut_bound,
      ``Cuts.lag_sign, ``Cuts.population_eval, ``Cuts.population_sum,
      ``Cuts.cost_ordered, ``Cuts.remove_pair, ``Cuts.pair_count,
      ``Cuts.expansion, ``Cuts.zero_sign, ``Cuts.nonzero_sign,
      ``Cuts.cutoff, ``Cuts.nonsquare, ``Cuts.moment,
      ``Cuts.tail,
      ``Signs.expand, ``Signs.even_count, ``Signs.cut_sum,
      ``Signs.Signing.squares, ``Signs.Signing.internal, ``Signs.Signing.cut,
      ``Signs.Signing.reflect, ``Signs.power_bound, ``Signs.ratio,
      ``Signs.loss_bound, ``Signs.cut_loss, ``Signs.Signing.half_cut,
      ``Signs.Signing.cut_bound, ``Signs.Signing.sum_bound, ``Signs.Signing.count_bound,
      ``Signs.paley_signing, ``Signs.paley_value, ``Signs.paley_grs,
      ``EvenSample.step, ``EvenSample.propagate, ``EvenSample.scaled_rec,
      ``EvenSample.even_rec, ``EvenSample.falling_lower, ``EvenSample.edge_range,
      ``EvenSample.diagonal_range, ``EvenSample.envelope, ``EvenSample.sample_lower,
      ``infinity_scale, ``finite_chart, ``serre_extended, ``roth_parity,
      ``degree_dimension, ``hyperplane, ``defining_form, ``subspace_reduction, ``subspace_bound,
      ``inversion, ``discrepancy, ``covering_of_lt, ``tournament,
      ``coeff_le, ``product_le, ``count_lower, ``middle_lower, ``threshold, ``covered,
      ``half_coverage, ``next_coverage, ``lag_ne, ``selfDual_iff_orth, ``scaled_orth,
      ``orth_scaled, ``grs_criterion, ``half_barrier, ``shifted_barrier, ``no_nodal,
      ``nodal_twist, ``additive_bound, ``product_avoidance, ``multiplicative_bound,
      ``roth_lempel_bound, ``elliptic_group_bound, ``singular_minor,
      ``pair_apply, ``pair_sum, ``parabola_gauss, ``target_gauss, ``parabola_missing,
      ``amgm_product, ``parabola_moments, ``unit_second_moment, ``phase_bounds,
      ``nodal_previous, ``nodal_second, ``quadratic_avoid, ``quadratic_target_empty,
      ``quadratic_exact, ``quadratic_log, ``quadratic_bound, ``quadratic_integer_bound,
      ``quadratic_large_real, ``quadratic_large, ``RateHalfMDS.columns, ``quadratic_mds,
      ``quadratic_roots, ``insert_moment, ``insert_delta, ``good_step,
      ``good_lower, ``H_le, ``paired_erase, ``cover_remove,
      ``cover_skip, ``cover_split, ``cover_count, ``edge_symm,
      ``edge_unique, ``edge_count, ``encode_edge, ``rel_upper,
      ``good_cover, ``hankel_exact, ``sequence_split, ``moment_expand,
      ``hankel_dichotomy, ``near_middle, ``four_thirds, ``hankel_log,
      ``multiplicative_log, ``codim_log, ``codim_large_real, ``codim_bound,
      ``lag_complement, ``complement_char, ``complement_sum, ``serre_bound,
      ``base_card, ``base_nodal, ``conjugate_diff, ``square_of_fixed,
      ``square_grs, ``square_value, ``strict_serre, ``strict_two,
      ``strict_eight,
      ``avoid_roth, ``avoid_add, ``group_obstruction,
      ``classical_gap, ``elliptic_gap, ``codim_gap,
      ``codim_certificate, ``insert_erase_sum, ``product_recurrence,
      ``sample_recurrence, ``sample_unit, ``sample_bound,
      ``Restricted.expo_apply, ``Restricted.eval_alternant, ``Restricted.expo_degree,
      ``Restricted.factorial_identity, ``Restricted.top_term, ``Restricted.test_coeff,
      ``Restricted.test_degree, ``Restricted.exponents, ``Restricted.zero_target,
      ``Restricted.saturation, ``additive_prime, ``roth_prime] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
