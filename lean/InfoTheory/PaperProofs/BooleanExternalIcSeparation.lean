import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Budgets
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Spectral
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.PlantedLaw
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.InputChecks
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Separation
import Lean

/-! The search-to-Boolean lift and the exponential separation between communication and external
information for total Boolean functions.

Lemma 1: `gadgetKernel_rows`, `gadgetKernel_columns`, `gadgetBit_balanced`,
`gadgetTensor_contraction`, `gadgetTensor_contraction_attained`, `plantedTable_pmf_eq_null_mul`,
`likelihood_expansion`, `likelihood_term_bound`. Lemma 2: `greedy_slices`,
`GoodSlice.mean_normalized`, `GoodSlice.normSq_normalized`, `GoodSlice.normSq_le`.
Lemma 3: `level_mass_bound`. Lemma 4: `heavy_card_lt`, `nonhit_bound`. Lemma 5: `discard_lt`,
`hit_gt`. Theorem 1: `search_to_boolean_lift`. Lemma 6: `source_protocol`.
Theorem 2: `exponential_separation`. Corollary 1: `no_subexponential_compression`.
Appendix: `scalar_small_error`, `scalar_hash_cost`, `scalar_success`.

Two published theorems enter as explicit hypotheses, never as axioms: `GlobalLevelInequality` and
`HiddenLayersHardness`. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

run_cmd do
  for result in #[``scalar_small_error, ``scalar_hash_cost, ``scalar_success,
      ``gadgetInput_card, ``gadgetKernel_rows, ``gadgetKernel_columns,
      ``gadget_likelihood_single, ``gadget_fiber_half, ``plantedLikelihood_factor,
      ``plantedLikelihood_expand, ``walsh_orthogonal, ``walsh_sq_sum, ``gadgetAverage_factor,
      ``gadgetAverage_sq_sum, ``gadgetAverage_contraction, ``gadgetAverage_contraction_attained,
      ``plantedTable_pmf_eq_null_mul, ``plantedTable_fixes_valid_bit, ``liftedBit_eq_planted,
      ``esComp_sum, ``esComp_orthogonal, ``parseval, ``efronStein_uniform,
      ``prodMean_levelPart_uniform, ``gadgetBit_balanced, ``gadgetTensor_contraction,
      ``gadgetTensor_contraction_attained, ``likelihood_expansion, ``likelihood_term_bound,
      ``likelihood_abs_bound, ``GoodSlice.freeDensity_ge, ``GoodSlice.mean_normalized,
      ``GoodSlice.normSq_normalized, ``GoodSlice.normSq_le, ``greedy_slices, ``level_mass_eq,
      ``level_mass_bound, ``heavyList_card_lt, ``heavy_card_lt, ``nonhit_bound,
      ``BoolProtocol.exists_coins, ``BoolProtocol.pad_error, ``SearchProtocol.pad_success,
      ``SearchProtocol.publicize_success, ``HasBoolProtocol.mono, ``plantedLaw_sum,
      ``liftedFunction_eq_of_support, ``DetProtocol.run_eq_iff, ``run_eq_iff_rect,
      ``sum_rect_density, ``discard_lt, ``condError_ge, ``det_error_eq, ``hit_gt,
      ``no_collision_prob, ``lift_run_prefix, ``lift_run_last, ``lift_wins_of_hit,
      ``lift_coin_success, ``lift_success_eq, ``lift_of_level, ``search_to_boolean_lift,
      ``validLeaves_nonempty, ``hiddenHeight_even, ``hiddenHeight_ge_two, ``condMutualInfo_flat,
      ``Protocol.alternate_run, ``Protocol.alternate_extInfo, ``BoolProtocol.alternate_error,
      ``source_run, ``source_error, ``source_flat, ``plantedLaw_symbol, ``source_extInfo,
      ``source_protocol, ``exponential_separation, ``subexponential_linear,
      ``no_subexponential_compression, ``no_linear_compression,
      ``globalLevelBound_one_coordinate, ``globalLevelBound_instance, ``hidden_layers_silent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
