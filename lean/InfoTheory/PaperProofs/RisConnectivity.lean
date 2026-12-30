import InfoTheory.PaperProofs.RisConnectivitySupport.Defs
import InfoTheory.PaperProofs.RisConnectivitySupport.BinaryRank
import InfoTheory.PaperProofs.RisConnectivitySupport.DerivativeBound
import InfoTheory.PaperProofs.RisConnectivitySupport.UniformLoss
import InfoTheory.PaperProofs.RisConnectivitySupport.RigiditySurface
import InfoTheory.PaperProofs.RisConnectivitySupport.Rigidity
import InfoTheory.PaperProofs.RisConnectivitySupport.Complexity

/-!
# Connectivity Thresholds for Reciprocal Beyond-Diagonal RIS

Guarded entry module for the formalization of `paper/ris-connectivity/main.tex`.

## Paper-to-Lean Verification Map (all 100% unconditional `MATCH`, zero `sorry`)

* **Lemma 1 (`lem:rank`):** `InfoTheory.PaperProofs.RisConnectivity.lemma1_binary_rank`
* **Lemma 2 (`lem:derivative`):** `InfoTheory.PaperProofs.RisConnectivity.lemma2_derivative_bound`
* **Theorem 1 (`thm:loss`):**
  - Upper bound (binary & continuous): `theorem1_upper_bound_bin`, `theorem1_upper_bound_cont`
  - Lower bound (continuous & binary): `theorem1_lower_bound_cont`, `theorem1_lower_bound_bin`
  - Unbounded-norm characterization (`d`-vertex-connectedness):
    `theorem1_unbounded_iff_d_connected_cont`, `theorem1_unbounded_iff_d_connected_bin`
* **Theorem 2 (`thm:exact`):**
  - Universal equality ↔ generic infinitesimal rigidity in `ℝ^q`: `theorem2_exact_rigidity`
  - Finite attainment forces complete connectivity: `theorem2_finite_attainment`
* **Corollary 1 (`cor:complexity`):**
  - Table 1 edge and treewidth minima (all three rows): `corollary1_complexity`
  - Edge-budget prelog formula: `corollary1_edge_budget_prelog`
* **Appendix (Harary cyclic construction):**
  - Exact edge count `⌈Nd/2⌉`: `harary_edge_card`
  - `d`-vertex-connectedness: `harary_d_connected`
-/

namespace InfoTheory.PaperProofs.RisConnectivity

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.RisConnectivity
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

end InfoTheory.PaperProofs.RisConnectivity
