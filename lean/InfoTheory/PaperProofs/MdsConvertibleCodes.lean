import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Integer
import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Middle
import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Separation
import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Nonlinear
import Lean.Util.CollectAxioms

/-! Verified parts of the conversion-bandwidth paper. The row converse
uses information sets and fixed-length counting instead of entropy.
Single-row achievability is expressed in linear forms. The simultaneous
constructions cover row-uniform and staggered profiles, plus a
rank criterion for two coupled profiles. -/
open InfoTheory.PaperProofs.MdsConvertibleCodes

run_cmd do
  for result in [
      ``uniform_factor, ``uniform_sharp, ``Layout.pairs_match, ``Layout.from_storage,
      ``Layout.systematic, ``Layout.unique_node, ``Layout.no_parity, ``Layout.paired, ``Layout.impossible,
      ``Tie.unequal, ``Tie.other, ``Equal.impossible, ``direct_456, ``direct_420,
      ``extension_test, ``two_profiles,
      ``Split.beats_tail, ``Split.edge_formula, ``Split.small, ``Split.Case.eval,
      ``Split.Case.exact_optimum, ``Split.Case.improves, ``Split.Regime.peak,
      ``Split.Regime.separation, ``Split.Regime.center_zero, ``Split.Regime.unique,
      ``Split.Regime.growth, ``Split.Regime.smallest, ``Split.Regime.bracket,
      ``Split.Regime.threshold, ``Split.Regime.zero_iff, ``Split.Regime.ties,
      ``Split.Regime.cutoff_bound, ``Split.minimum_five, ``Split.five_witness,
      ``Packing.packed_bound, ``Packing.shape, ``Packing.attain_budget,
      ``Packing.packed_encoder, ``Packing.prefix_card,
      ``Separation.parameters, ``Separation.bounds, ``Separation.attain_bounds,
      ``Separation.label, ``Separation.tiny_bound, ``Separation.tiny_pair,
      ``Separation.necessary, ``Separation.sufficient, ``Row.matched_floor, ``variable_realize,
      ``Row.largest_bound, ``Conversion.divisibility, ``Conversion.converse, ``Conversion.optimal,
      ``matching_bound, ``Storage.cut, ``Row.node_cut, ``Row.feasible, ``Row.cost,
      ``geometric, ``parity_rank, ``final_mds, ``translate, ``choose_all, ``complete, ``integral,
      ``Integral.rank_budget, ``residual_dim, ``realize_point, ``rational_optimum, ``optimum_row,
      ``high_bound, ``high_floor, ``high_unique, ``high_staggered, ``low_staggered,
      ``balanced_forced, ``low_arbitrary, ``low_tight, ``low_necessary, ``low_formula, ``regime_one, ``Middle.regime_middle,
      ``Middle.necessity, ``Middle.sufficiency, ``Row.floor_necessary, ``aggregate,
      ``rado, ``nested, ``staggered, ``staggered_optimum,
      ``two_groups, ``whole_competitor, ``whole_minimum, ``split_optimum, ``split_formula, ``whole_tail,
      ``uniform_rows, ``lp_relabel,
      ``basic_cut, ``master_converse, ``attain, ``projection, ``stability,
      ``partition_min, ``write_eq, ``stability_total, ``retire_point, ``retire,
      ``promote, ``promote_one, ``necessary, ``Row.active, ``Row.Uniform.divisible,
      ``capped_column, ``potential] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms {extra}"
