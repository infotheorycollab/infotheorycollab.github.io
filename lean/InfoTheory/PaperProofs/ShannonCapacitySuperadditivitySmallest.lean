import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.GraphTK33
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.TheoremG15
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.TheoremG14
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.PropositionG13
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.CorollaryC7Barrier
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.TheoremLower

/-!
# Tighter Bounds on the Smallest Superadditive Pair for the Shannon Capacity of Graphs

Umbrella module re-exporting all numbered results from the Note Preprint
*Tighter Bounds on the Smallest Superadditive Pair for the Shannon Capacity of Graphs*:
* Lemma 1 (`lem:basic`(1)–(5)): `capacity_le_of_cohom`, `lovaszTheta_le_of_cohom`,
  `lovaszTheta_le_of_dual_psd`, `lovaszTheta_lt_of_dual_posDef`,
  `lovaszTheta_ge_of_primal_psd`, `lovaszTheta_mul_compl_ge_card`,
  `lovaszTheta_disjointUnion_le`, `shannonCapacity_disjointUnion_of_cliqueCover`
* Lemma 2 (`lem:unbalanced`): `unbalanced_binomial_lower`, `unbalanced_binomial_lower_of_indep`
* Theorem 1 (`thm:G15`): `G15_alpha_capacity_minrank`, `lovaszTheta_G15_compl_eq`,
  `lovaszTheta_G15_eq`, `theorem_G15`
* Theorem 2 (`thm:G14`): `G14_alpha_capacity_minrank`, `lovaszTheta_G14_compl_lt`, `theorem_G14`
* Proposition 1 (`prop:G13`): `G13_alpha_capacity_minrank`, `lovaszTheta_G13_ge`, `proposition_G13`
* Theorem 3 (`thm:lower`(a)–(d)): `theorem_lower_a`, `theorem_lower_b`,
  `theorem_lower_c`, `theorem_lower_d`
* Corollary 1 (`cor:c7-barrier`): `lovaszTheta_compl_cycle7_eq`,
  `capacity_compl_eq_theta_of_product_ge`, `corollary_c7_barrier`,
  `corollary_c7_barrier_contrapositive`

All exported theorems are verified below to depend ONLY on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let namespaceName : Name := `InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
  let required := [
    namespaceName ++ `capacity_le_of_cohom,
    namespaceName ++ `lovaszTheta_le_of_cohom,
    namespaceName ++ `lovaszTheta_le_of_cliqueCover,
    namespaceName ++ `lovaszTheta_le_of_dual_psd,
    namespaceName ++ `lovaszTheta_lt_of_dual_posDef,
    namespaceName ++ `lovaszTheta_ge_of_primal_psd,
    namespaceName ++ `lovaszTheta_mul_compl_ge_card,
    namespaceName ++ `lovaszTheta_disjointUnion_le,
    namespaceName ++ `shannonCapacity_disjointUnion_of_cliqueCover,
    namespaceName ++ `unbalanced_binomial_lower,
    namespaceName ++ `unbalanced_binomial_lower_of_indep,
    namespaceName ++ `G15_alpha_capacity_minrank,
    namespaceName ++ `lovaszTheta_G15_compl_eq,
    namespaceName ++ `lovaszTheta_G15_eq,
    namespaceName ++ `theorem_G15,
    namespaceName ++ `G14_alpha_capacity_minrank,
    namespaceName ++ `lovaszTheta_G14_compl_lt,
    namespaceName ++ `theorem_G14,
    namespaceName ++ `G13_alpha_capacity_minrank,
    namespaceName ++ `lovaszTheta_G13_ge,
    namespaceName ++ `proposition_G13,
    namespaceName ++ `lovaszTheta_compl_cycle7_eq,
    namespaceName ++ `capacity_compl_eq_theta_of_product_ge,
    namespaceName ++ `corollary_c7_barrier,
    namespaceName ++ `corollary_c7_barrier_contrapositive,
    namespaceName ++ `five_vertex_alpha2_omega2_iso_C5,
    namespaceName ++ `ext6_trichotomy,
    namespaceName ++ `theorem_lower_a,
    namespaceName ++ `theorem_lower_b,
    namespaceName ++ `theorem_lower_c,
    namespaceName ++ `theorem_lower_d]
  let mut checked : NameSet := {}
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name then
      if let .thmInfo _ := info then
        checked := checked.insert name
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            throwError "{name} depends on nonstandard axiom {dependency}"
  for name in required do
    unless checked.contains name do
      throwError "Axiom guard did not check {name}"
  logInfo m!"ShannonCapacitySuperadditivitySmallest axiom guard checked {checked.toList.length} public theorems"
