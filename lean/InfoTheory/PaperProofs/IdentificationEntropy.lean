import Lean
import InfoTheory.PaperProofs.IdentificationEntropySupport.MetricPartition
import InfoTheory.PaperProofs.IdentificationEntropySupport.Packing
import InfoTheory.PaperProofs.IdentificationEntropySupport.QuantumModel
import InfoTheory.PaperProofs.IdentificationEntropySupport.ClassicalModel
import InfoTheory.PaperProofs.IdentificationEntropySupport.BudgetAllocation
import InfoTheory.PaperProofs.IdentificationEntropySupport.Converse
import InfoTheory.PaperProofs.IdentificationEntropySupport.TreeExtraction
import InfoTheory.PaperProofs.IdentificationEntropySupport.Regularization
import InfoTheory.PaperProofs.IdentificationEntropySupport.Tests
import InfoTheory.PaperProofs.IdentificationEntropySupport.MultiscaleCode
import InfoTheory.PaperProofs.IdentificationEntropySupport.ClassicalAchievability
import InfoTheory.PaperProofs.IdentificationEntropySupport.QuantumAchievability
import InfoTheory.PaperProofs.IdentificationEntropySupport.Theorem1
import InfoTheory.PaperProofs.IdentificationEntropySupport.Consequences
import InfoTheory.PaperProofs.IdentificationEntropySupport.Corollaries

/-!
# Deterministic Identification by Multiscale Testing under Input Costs

Guarded entry module verifying all five numbered results of
`paper/identification-entropy/main.tex` with zero `sorry` and standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 1** (`lem:partition`): `lemma1_random_partition`
- **Theorem 1** (`thm:sandwich`):
  - Classical unconstrained: `theorem1_classical_unconstrained_upper_exp`,
    `theorem1_classical_unconstrained_upper_fixed`,
    `theorem1_classical_unconstrained_lower_exp`,
    `theorem1_classical_unconstrained_lower_fixed`
  - Quantum unconstrained: `theorem1_quantum_unconstrained_upper_exp`,
    `theorem1_quantum_unconstrained_upper_fixed`,
    `theorem1_quantum_unconstrained_lower_exp`,
    `theorem1_quantum_unconstrained_lower_fixed`
  - Classical cost-constrained: `theorem1_classical_cost_upper_exp`,
    `theorem1_classical_cost_upper_fixed`,
    `theorem1_classical_cost_lower_exp`,
    `theorem1_classical_cost_lower_fixed`
  - Quantum cost-constrained: `theorem1_quantum_cost_upper_exp`,
    `theorem1_quantum_cost_upper_fixed`,
    `theorem1_quantum_cost_lower_exp`,
    `theorem1_quantum_cost_lower_fixed`
- **Corollary 1** (`cor:capacity`): `corollary1_classical_unconstrained_exp`,
  `corollary1_classical_unconstrained_fixed`, `corollary1_quantum_unconstrained_exp`,
  `corollary1_quantum_unconstrained_fixed`, `corollary1_classical_cost_exp`,
  `corollary1_stretched_exponential`, `corollary1_strong_converse_classical`
- **Corollary 2** (`cor:reliability`): `corollary2_classical_unconstrained`,
  `corollary2_quantum_unconstrained`
- **Corollary 3** (`cor:parallel`): `corollary3_parallel_classical`,
  `corollary3_parallel_quantum`
-/

open Lean in
run_cmd do
  for result in #[
      -- Lemma 1 (CKR/Mendel–Naor random metric partition)
      ``InfoTheory.PaperProofs.IdentificationEntropy.lemma1_random_partition,
      ``InfoTheory.PaperProofs.IdentificationEntropy.exists_multiscale_padded_partitions,
      -- Core building blocks (budget allocation, regularization, tree extraction, tests)
      ``InfoTheory.PaperProofs.IdentificationEntropy.cost_budget_allocation,
      ``InfoTheory.PaperProofs.IdentificationEntropy.unconstrained_packing_truncation,
      ``InfoTheory.PaperProofs.IdentificationEntropy.exists_multiscale_tree,
      ``InfoTheory.PaperProofs.IdentificationEntropy.quantumKL_ge_hellingerSq,
      ``InfoTheory.PaperProofs.IdentificationEntropy.quantum_second_moment_le,
      ``InfoTheory.PaperProofs.IdentificationEntropy.regClassicalKL_ge_hellingerSq,
      ``InfoTheory.PaperProofs.IdentificationEntropy.regClassical_second_moment_le,
      ``InfoTheory.PaperProofs.IdentificationEntropy.classical_bernstein_tail,
      ``InfoTheory.PaperProofs.IdentificationEntropy.finite_prod_bernstein_tail,
      ``InfoTheory.PaperProofs.IdentificationEntropy.quantum_spectral_cutoff,
      ``InfoTheory.PaperProofs.IdentificationEntropy.classical_multiscale_code,
      ``InfoTheory.PaperProofs.IdentificationEntropy.quantum_multiscale_code,
      -- Theorem 1 (Uniform packing sandwich across all regimes)
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_unconstrained_upper_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_unconstrained_upper_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_unconstrained_lower_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_unconstrained_lower_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_unconstrained_upper_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_unconstrained_upper_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_unconstrained_lower_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_unconstrained_lower_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_cost_upper_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_cost_upper_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_cost_lower_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_classical_cost_lower_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_cost_upper_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_cost_upper_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_cost_lower_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.theorem1_quantum_cost_lower_fixed,
      -- Corollary 1 (Capacity coefficients, stretched exponential, strong converse)
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_classical_unconstrained_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_classical_unconstrained_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_quantum_unconstrained_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_quantum_unconstrained_fixed,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_classical_cost_exp,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_stretched_exponential,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary1_strong_converse_classical,
      -- Corollary 2 (Small-exponent reliability function)
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary2_classical_unconstrained,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary2_quantum_unconstrained,
      -- Corollary 3 (Parallel product channels and superactivation)
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary3_parallel_classical,
      ``InfoTheory.PaperProofs.IdentificationEntropy.corollary3_parallel_quantum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
