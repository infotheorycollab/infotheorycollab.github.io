import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.C7
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Barrier
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Conservation
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeTable
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Corollary
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Cyclotomic

/-!
# Shannon capacity of odd-cycle complements: paper results

Entry module for the manuscript "Subtree-Freeing Recurrences, Binary-Expansion Optimality, and
New Lower Bounds on the Shannon Capacity of Odd-Cycle Complements".

Correspondence with the numbered results of the paper (`G q = (cycleGraph q)ᶜ`,
`a q n = α(G q ^{⊠n})`):

* **Lemma 1** (free-coordinate substitution) — `Patterns.pattern_recurrence`,
  `Patterns.le_shannonCapacity_of_pattern`, `Patterns.exists_unique_pos_root`.
* **Theorem 1** (binary-expansion bounds, sharpness, the second `m = 1` expansion) —
  `Expansion.expansion_bounds`, `Expansion.zhu_exp`, `Expansion.zhu_injective`,
  `Expansion.alt_exp`, `Expansion.alt_parity_type`.
* **Corollary 1** (optimality of `r_k`) — `Corollary.cor_rk_lower`, `Corollary.cor_rk_attained`.
* **Proposition 1** (single-cycle barrier) — `Barrier.barrier`.
* **Lemma 2** (conservation law) — `Conservation.conservation_ext`,
  `Conservation.conservation_int`, `Conservation.skel_ext_count`.
* **Theorem 2** (subtree-freeing recurrence) —
  (a) `Subtree.family_pairwise`, `Subtree.famPat_sep`, `Subtree.family_weight`,
  `Subtree.family_stars_le`, `Subtree.family_stars_attained`;
  (b) `Subtree.subtree_recurrence`, `Subtree.subtree_root_existsUnique`,
  `Subtree.subtree_root_le_capacity`, `Subtree.subtree_root_gt_zhu`,
  `Subtree.subtree_capacity_gt_zhu`;
  (c) `Subtree.poly_k`, `Subtree.root_bracket_k`, `Subtree.capacity_gt_q`
  (`k = 5, 6, 7, 8`, `q = 11, 13, 15, 17`); the polynomials `P_3`, `P_4` quoted in Section V are
  `Subtree.coeff_3`, `Subtree.coeff_4`.
* **Theorem 3** (`C̄₇`) — `C7.c7_recurrence`, `C7.c7_a5`, `C7.c7_a4`, `C7.c7_a9`,
  `C7.pow634_eq`, `C7.c7_root_unique`, `C7.c7_root_bracket`, `C7.c7_root_le_capacity`,
  `C7.c7_capacity_gt`, `C7.c7_beats_single_cycle`.
* **Proposition 2** (cyclotomic irrationality) — `Cyclotomic.theta_pow_irrational`,
  `Cyclotomic.theta_cycle_pow_irrational`, and, under the cited input
  `CitedInputs.LovaszThetaOddCycleComplUpper q` (Lovász 1979, Cor. 5 and Thm. 8, upper-bound
  direction; instance `q = 7` proved in `CitedInputs.lovaszThetaOddCycleComplUpper_seven`),
  `Cyclotomic.alpha_lt_theta_pow`.

Not formalized (stated as remarks in the paper): uniqueness of Zhu's expansion for `m ≥ 2`, and
the barrier-breaking / asymptotic amplification statements.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplements

open InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport

run_cmd do
  let ns := `InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport
  for result in #[`Patterns.pattern_recurrence, `Patterns.le_shannonCapacity_of_pattern,
      `Patterns.exists_unique_pos_root,
      `Expansion.expansion_bounds, `Expansion.zhu_exp, `Expansion.zhu_injective,
      `Expansion.alt_exp, `Expansion.alt_parity_type,
      `Corollary.cor_rk_lower, `Corollary.cor_rk_attained,
      `Barrier.barrier,
      `Conservation.conservation_ext, `Conservation.conservation_int,
      `Conservation.skel_ext_count,
      `Subtree.family_pairwise, `Subtree.famPat_sep, `Subtree.family_weight,
      `Subtree.family_stars_le, `Subtree.family_stars_attained,
      `Subtree.subtree_recurrence, `Subtree.subtree_root_existsUnique,
      `Subtree.subtree_root_le_capacity, `Subtree.subtree_root_gt_zhu,
      `Subtree.subtree_capacity_gt_zhu,
      `Subtree.coeff_3, `Subtree.coeff_4, `Subtree.r_3, `Subtree.r_4, `Subtree.d4_3, `Subtree.d4_4,
      `Subtree.r_5, `Subtree.d4_5, `Subtree.poly_5, `Subtree.root_bracket_5, `Subtree.capacity_gt_11,
      `Subtree.r_6, `Subtree.d4_6, `Subtree.poly_6, `Subtree.root_bracket_6, `Subtree.capacity_gt_13,
      `Subtree.r_7, `Subtree.d4_7, `Subtree.poly_7, `Subtree.root_bracket_7, `Subtree.capacity_gt_15,
      `Subtree.r_8, `Subtree.d4_8, `Subtree.poly_8, `Subtree.root_bracket_8, `Subtree.capacity_gt_17,
      `C7.c7_recurrence, `C7.c7_a5, `C7.c7_a4, `C7.c7_a9, `C7.pow634_eq, `C7.c7_root_unique,
      `C7.c7_root_bracket, `C7.c7_root_le_capacity, `C7.c7_capacity_gt, `C7.c7_beats_single_cycle,
      `Cyclotomic.theta_pow_irrational, `Cyclotomic.theta_cycle_pow_irrational,
      `Cyclotomic.alpha_lt_theta_pow, `CitedInputs.lovaszThetaOddCycleComplUpper_seven] do
    let name := ns ++ result
    unless (← Lean.getEnv).contains name do
      throwError "missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplements
