import InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength
import InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Defs
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Seed6
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Adaptive
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.SCC
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Affine
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.PentagonSeed

/-!
# Adaptive Interval Splitting, Cross-Collision Obstructions, and Small-Length Bounds for the Zero-Error Binary Adder Channel

Top-level entry module re-exporting all formalized results and verifying via `run_cmd`
that every stated theorem, proposition, lemma, and corollary depends solely on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Definition 1 & UD restriction**: `PathAllowanceCode`, `ud_of_pathAllowanceCode`
- **Six-bit `15 × 16` seed certificate**: `seedA0_card`, `seedB0_card`, `seedC0_card`,
  `seedE0_card`, `seedB0_compl_closed`, `seed_isAdderMACCode`, `seed_const_drop`
- **Theorem 1** (`thm:pentagon`): `pentagon_ud_count`, `pentagon_sum_capacity_lower`,
  `pentagonSeed_sum_capacity_lower`, `pentagonSeed_length_twelve`,
  `pentagonSeed_length_eighty_four`
- **Corollary 1** (`cor:shannon-obstruction`): `rate_lt_capacity_of_collision_shannon`,
  `rate_lt_capacity_of_isolated_pentagon`
- **Lemma 1** (`lem:group-collision`): `sigma_injective`, `group_collision_law`
- **Definition 2 & Theorem 2** (`thm:adaptive-pa`): `BoxTree`, `BoxTree.Leaf.eq_of_close`,
  `adaptive_box_tree_pa`
- **Proposition 1** (`prop:pa-lift`): `pa_lift`, `pa_lift_card_P`, `pa_lift_card_B`
- **Theorem 3** (`thm:scc-obstruction`): `scc_obstruction_bound`, `scc_obstruction_not_attained`
- **Corollary 3** (`cor:acyclic-complement`): `acyclic_complement_obstruction`
- **Proposition 2** (`prop:coset-cayley`): `collisionGraph_same_coset`, `coset_cayley_iso`
- **Theorem 4** (`thm:affine-converse`): `affine_product_converse_nat`,
  `affine_product_converse`, `affine_converse_tight_n2`
- **Proposition 3** ($n \le 3$ and thresholds): `ZeroErrorMacAdderSmallLength.*` and
  `ZeroErrorMacAdderLengthThree.*`.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let explicitTargets : List Name := [
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagon_ud_count,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagon_sum_capacity_lower,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeedK_card,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_disjoint,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_isolated,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_cycle,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_sum_capacity_lower,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_length_twelve,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pentagonSeed_length_eighty_four,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.rate_lt_capacity_of_collision_shannon,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.rate_lt_capacity_of_isolated_pentagon,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.ud_of_pathAllowanceCode,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seedA0_card,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seedB0_card,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seedC0_card,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seedE0_card,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seedB0_compl_closed,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seed_isAdderMACCode,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.seed_const_drop,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.sigma_injective,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.group_collision_law,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.BoxTree.Leaf.eq_of_close,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.adaptive_box_tree_pa,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pa_lift,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pa_lift_card_P,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.pa_lift_card_B,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.scc_obstruction_bound,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.scc_obstruction_not_attained,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.acyclic_complement_obstruction,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.collisionGraph_same_coset,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.coset_cayley_iso,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.linear_block_clique_cover,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.affine_product_converse_nat,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.affine_product_converse,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdder.affine_converse_tight_n2,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.capacity_ge_log2_240_div_6,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attained_at_one,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength.not_attained_at_two,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.card_mul_le_fourteen,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.exists_card_mul_eq_fourteen,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.not_attainedAt_three,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.attaining_length_ge_four,
    ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.thresholds_sharp
  ]
  for result in explicitTargets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter (!allowed.contains ·)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.ZeroErrorMacAdder
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {explicitTargets.length} explicit targets and {checked} namespace theorems."
