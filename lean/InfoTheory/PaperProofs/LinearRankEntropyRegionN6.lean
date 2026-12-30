import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.NonSemialgebraic
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.NonClosed

/-!
# The closed linear rank cone is not semialgebraic for ten subspaces

Entry module. The main statements are

* `norm_rankVec_sub_le` (Lemma 1), `Config.parity_bound`, `Config.ambient_bound` (Proposition 1);
* `wF_box`, `comparisons`, `comparisons_of_square` (Lemma 2);
* `repair_full`, `faceFmt_exposed`, `face10_exposed`, `transfer` (Theorem 1);
* `isClosed_image_face` (Lemma 3), `exact_projection` (Theorem 2);
* `sharp_dimension`, `closedRankCone_not_semialgebraic`, `closedRankCone_not_polyhedron`
  (Theorem 3);
* `not_mem_rankCone`, `rankCone_not_closed` (Corollary 1).

The only cited input is the Tarski-Seidenberg theorem, an explicit hypothesis `TarskiSeidenberg`
of `closedRankCone_not_semialgebraic`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.LinearRankEntropyRegionN6
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
