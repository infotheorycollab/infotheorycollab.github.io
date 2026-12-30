module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Boundary
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Inversion
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Orbits
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Layers
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Crossover
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Symmetric
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Sharpness
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Quadrilateral
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Concluding
import Lean.Util.CollectAxioms

/-!
# Service rate regions of Reed–Muller codes

Boolean coordinates are encoded by their supports.
The declarations below concern exact fractional routing, the reductions
in Lemma 1, the infinite ranges of Theorems 1, 2 and 4, Theorems 3, 5 and 7,
and the systematic intersection and surcharge
inequalities and sharpness construction of Remark 3.
-/

open Lean InfoTheory.PaperProofs.ReedMullerServiceRateRegions in
run_cmd do
  for result in #[``price_bound, ``cover_cut, ``codeword_cut, ``basis_a, ``surcharge,
      ``uniform_systematic, ``degree_iff, ``standard_recovery, ``coset, ``recovery_dual,
      ``lp_duality, ``minimum_prices, ``compact_region, ``total_max,
      ``min_weight, ``systematic_intersection, ``nonsingleton_hit, ``basis_b_capacity,
      ``systematic_surcharge, ``basis_c, ``symmetric_duality, ``systematic_coset,
      ``monomial_peak, ``systematic_peak, ``basis_b_uniform, ``object_count,
      ``systematic_dimension, ``codim_count, ``basis_b_monomial, ``ratio_asymptotic,
      ``uniform_weighted, ``symmetric_max, ``ratio_max,
      ``orbit_iff, ``pair_iff, ``six_orbits, ``representatives, ``layer_reduction,
      ``parity_weighted, ``plane_average, ``top_budget, ``outside_budget,
      ``symmetric_bounds, ``symmetric_sufficient, ``threshold_iff, ``uniform_strict,
      ``below_uniform, ``crossover, ``first_crossovers, ``second_order_tail, ``third_order_tail,
      ``symmetric_simplex, ``symmetric_sandwich, ``codim_expansions, ``codim_theta,
      ``pair_distance, ``pair_sum, ``pair_corner_iff, ``ysz_outer, ``ysz_iff,
      ``top_facet, ``top_corner, ``top_polytope, ``cod_geometry, ``cod_facet, ``codim_polytope,
      ``second_weight, ``ratio_lower, ``parity_ratio, ``ratio_tail, ``positive_dual, ``rho_large,
      ``even_achievable, ``odd_achievable, ``even_exact, ``odd_exact,
      ``odd_minimum, ``odd_primal, ``odd_ratio, ``odd_aggregate, ``positive_gain,
      ``location, ``gain_scale, ``benchmark_scale, ``exponential_gain, ``cod_pair_upper,
      ``cod_ratio_strict, ``cod_ratio_error, ``pair_ceiling_limit,
      ``low_sys, ``low_generates, ``low_set, ``low_sharp, ``sharp_route, ``sharp_surcharge] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
