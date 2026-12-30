import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.MatrixHelpers
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.Definitions
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.ProductReductions
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.HierarchyDuality
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.IndefiniteRemainder
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.LinearPovmBetaStar
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.OddCycleSlack
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.OddCycleBounds
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.OddCycleAsym

/-!
# Entanglement-Assisted Zero-Error Capacity of Odd-Cycle Strong Products and State-Weighted Orthogonal Packings

Entry module collecting all formalized results for the preprint
`paper/entanglement-assisted-zero-error-odd-cycles/main.tex`:
- Proposition 1 (`prop_hierarchy_a`, `prop_hierarchy_b`)
- Lemma 1 (`powers_stormer`, `lemma_indef_rb_norm`, `lemma_indef_y_lower`, `lemma_indef_avg_upper`)
- Lemma 2 (`lemma_slack_sym`, `lemma_slack_asym`)
- Theorem 1(a)–(c) (`theorem_odd_cycles_a`, `theorem_odd_cycles_a_asym`,
  `theorem_odd_cycles_b_uniform`, `theorem_odd_cycles_b_exact`,
  `theorem_odd_cycles_c_uniform`, `theorem_odd_cycles_c_asymp`)
- Proposition 2 (`prop_frac_red_alphaStar`, `prop_frac_red_disjoint`, `prop_frac_red_alphaP`)
- Lemma 3 (`lemma_excl`)
- Theorem 2 (`theorem_linear_povm`)
- Corollary 1(a)–(d) (`corollary_beta_families_a`, `corollary_beta_families_b`,
  `corollary_beta_families_c`, `corollary_beta_families_d`)

All declarations are checked below to depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
