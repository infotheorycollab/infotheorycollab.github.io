import InfoTheory.PaperProofs.CernyRankTwo
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Complexity
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Coupling
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.GeneralMap
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.SingleCycle
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourStateCert
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourState

/-!
# Reset Sequences for Intersymbol-Interference Channels:
# Arbitrary Transformations with Simple Idempotents and a Four-State Structural Reduction

Top-level paper-proof verification module exporting all analytical results of the manuscript
and checking that every exported theorem depends strictly on the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Result Index

* **Lemma 1** (`lem:schwarz`, positive-column bound & strictness):
  `BoolMat.posColExp_le`, `BoolMat.posColExp_lt_of_reducible`,
  `BoolMat.posColExp_le_of_cycle`, `BoolMat.posColExp_lt_of_short_cycle`
* **Theorem 1** (`thm:one-perm`, Boolean rank formula, synchronization criterion, Černý bound,
  and extremal uniqueness of `C_n`):
  `OnePerm.one_perm_lower_bound`, `OnePerm.one_perm_upper_bound`,
  `OnePerm.sync_iff_posCol_schwarz`, `OnePerm.cerny_of_one_perm_simple_idemp`,
  `OnePerm.extremal_implies_cerny_cycle`, `OnePerm.cerny_cycle_rt_ge`
* **Theorem 2** (`thm:complexity`, sharp complexity dichotomy Set Cover reductions & NP bounds):
  `Complexity.invAut_onePerm`, `Complexity.invPerm_fpf`, `Complexity.invAut_rt_le_add_one`,
  `Complexity.invAut_iff_set_cover`, `Complexity.subset_sync_witness_le_sub_one`,
  `Complexity.subAut_all_simple`, `Complexity.subAut_fixes_z`, `Complexity.subAut_layer_strict`,
  `Complexity.subAut_iff_set_cover`
* **Lemma 2** (`lem:short-sinks`, short-excursion sink equivalence):
  `Excursions.short_excursion_sinks_eq`
* **Lemma 3** (`lem:coupling`, uniform-marginal short-translate coupling):
  `Coupling.couplingWeight_pos`, `Coupling.couplingWeight_sum`,
  `Coupling.couplingWeight_marginal_left`, `Coupling.couplingWeight_marginal_right`,
  `Coupling.coupling_agree_all`
* **Theorem 3** (`thm:general-map`, arbitrary transformation + simple idempotents):
  `GeneralMap.general_map_necessity`, `GeneralMap.general_map_rank_ge_sinks`,
  `GeneralMap.general_map_cyclic_image_achievable`, `GeneralMap.general_map_min_rank_word`,
  `GeneralMap.general_map_cerny_bound`
* **Proposition 1** (`prop:single-cycle`, single-cycle gcd & `2h + 1` tightness):
  `SingleCycle.single_cycle_sinks_and_min_rank`,
  `SingleCycle.single_cycle_shortest_compress`, `SingleCycle.sharpChain_tight`
* **Proposition 2** (`prop:prefix-baseline`, low-rank prefix bounds, `n ≤ 3`, `2^n - n - 1`):
  `CernyRankTwo.exists_reset_le_of_prefix`, `CernyRankTwo.exists_reset_le_of_rank_two`,
  `CernyRankTwo.statement_of_letter_rank_le_two`, `CernyRankTwo.statement_of_le_three`,
  `CernyRankTwo.exists_reset_le_two_pow_sub`
* **Lemma 4** (`lem:refined-prefix`, mergeable-pair refined prefix bounds):
  `FourState.exists_reset_le_of_nonmergeable_pairs`, `FourState.exists_compress_three_le`
* **Theorem 4** (`thm:four-state-red`, 4-state reduction to 18-map universe `U`):
  `FourState.four_state_reduction_to_U`
* **Corollary 1** (`cor:four-state`, unconditional 4-state arbitrary-alphabet Černý bound):
  `FourState.statement_of_eq_four`
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourState

open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport

run_cmd do
  for result in #[
      -- Lemma 1
      ``BoolMat.posColExp_le,
      ``BoolMat.posColExp_lt_of_reducible,
      ``BoolMat.posColExp_le_of_cycle,
      ``BoolMat.posColExp_lt_of_short_cycle,
      -- Theorem 1
      ``OnePerm.one_perm_lower_bound,
      ``OnePerm.one_perm_upper_bound,
      ``OnePerm.sync_iff_posCol_schwarz,
      ``OnePerm.cerny_of_one_perm_simple_idemp,
      ``OnePerm.extremal_implies_cerny_cycle,
      ``OnePerm.cerny_cycle_rt_ge,
      -- Theorem 2
      ``Complexity.invAut_onePerm,
      ``Complexity.invPerm_fpf,
      ``Complexity.invPerm_invol,
      ``Complexity.invAut_rt_le_add_one,
      ``Complexity.invAut_iff_set_cover,
      ``Complexity.subset_sync_witness_le_sub_one,
      ``Complexity.subAut_all_simple,
      ``Complexity.subAut_fixes_z,
      ``Complexity.subAut_layer_strict,
      ``Complexity.subAut_iff_set_cover,
      -- Lemma 2
      ``Excursions.short_excursion_sinks_eq,
      -- Lemma 3
      ``Coupling.couplingWeight_pos,
      ``Coupling.couplingWeight_sum,
      ``Coupling.couplingWeight_marginal_left,
      ``Coupling.couplingWeight_marginal_right,
      ``Coupling.coupling_agree_all,
      -- Theorem 3
      ``GeneralMap.general_map_necessity,
      ``GeneralMap.general_map_rank_ge_sinks,
      ``GeneralMap.general_map_cyclic_image_achievable,
      ``GeneralMap.general_map_min_rank_word,
      ``GeneralMap.general_map_cerny_bound,
      -- Proposition 1
      ``SingleCycle.single_cycle_sinks_and_min_rank,
      ``SingleCycle.single_cycle_shortest_compress,
      ``SingleCycle.sharpChain_tight,
      -- Proposition 2
      ``CernyRankTwo.exists_reset_le_of_prefix,
      ``CernyRankTwo.exists_reset_le_of_rank_two,
      ``CernyRankTwo.statement_of_letter_rank_le_two,
      ``CernyRankTwo.statement_of_le_three,
      ``CernyRankTwo.exists_reset_le_two_pow_sub,
      -- Lemma 4, Theorem 4, Corollary 1
      ``FourState.exists_reset_le_of_nonmergeable_pairs,
      ``FourState.exists_compress_three_le,
      ``FourState.four_state_reduction_to_U,
      ``FourStateCert.exists_reset_le_nine_of_in_U,
      ``FourState.statement_of_eq_four
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CernyIdempotentFourState
