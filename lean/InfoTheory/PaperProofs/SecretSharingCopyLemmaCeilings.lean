import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.Core
import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.CopyCeiling
import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.UniversalFieldRep
import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.Depth0ArityCeiling
import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.MatchingSelectors

/-!
# Formalization of "Sharp Linear Ceilings for Copy-Lemma and Bounded-Arity Proof Systems in Secret Sharing"

This entry module imports all five support modules and certifies via `run_cmd` that every
exported theorem in `InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings` depends solely on
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1** (`copy_lemma_ceiling`) and Eq. (6) (`binary_copy_ceiling`) in `CopyCeiling`
- **Lemma 1** (`marked_gU_rep`), **Lemma 2** (`signed_predicate_marked_rep`, `signed_predicate_rep`),
  **Theorem 2** (`joint_copy_arity_ceiling`), and **Corollary 1** (`joint_depth_arity_barrier`)
  in `UniversalFieldRep`
- **Theorem 3** (`depth0_arity_ceiling`) and depth-0 barrier (`depth0_arity_barrier`)
  in `Depth0ArityCeiling`
- **Theorem 4** (`matching_selector_fractional_packing`, `matching_selector_ordered_bundle`),
  **Corollary 2** (`total_share_improvement`, `total_share_full_factorization`,
  `helper_inflation_tradeoff`, `antichain_helper_compression`, `affine_matching_lower_bound`),
  and **Proposition 1** (`balanced_equality_conditions`, `gamma2_lower_bounds`)
  in `MatchingSelectors`
-/

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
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

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
