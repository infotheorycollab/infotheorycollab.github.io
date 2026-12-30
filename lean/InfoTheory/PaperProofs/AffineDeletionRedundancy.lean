import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Defs
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.ConverseArith
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Converse
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Separation
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.MarkerAlgebra
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.AchievabilityPath
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Achievability

/-!
# Sharp Redundancy of Binary Affine Deletion Codes

Guarded entry module for the complete Lean 4 formalization of *Sharp Redundancy of Binary
Affine Deletion Codes* (`paper/affine-deletion-redundancy/main.tex`):

- **Lemma 1** (`lem:interval`): `interval_length_le_add_rank` (in `Converse.lean`).
- **Theorem 1** (`th:lower`): `affine_deletion_converse` (in `Converse.lean`) — exact
  nonasymptotic lower bound `⌈2 √(s (n + s + 1))⌉ - 3 s ≤ A_t(n)` for all `1 ≤ t ≤ n`,
  `s = 2t - 1`.
- **Theorem 2** (`th:upper`): `variable_marker_code_bound`, `affine_deletion_achievability`,
  and `affine_deletion_asymptotic` (in `Achievability.lean`) — matching upper bound
  `A_{t(n)}(n) ≤ 2 √(s n) + O(t^2 log₂ n + t log₂^2 n)` and `A_{t(n)}(n) / (2 √(s n)) → 1`
  whenever `limsup t(n)^5 / n < 32 / 9`.
- **Theorem 3** (`th:gap`): `affine_rate_loss_liminf`, `unrestricted_rate_loss_limsup`, and
  `strict_separation_small_delta` (in `Separation.lean`) — positive-fraction rate-loss
  separation between binary affine and unrestricted deletion codes.
-/

open Lean InfoTheory.PaperProofs.AffineDeletionRedundancy in
run_cmd do
  for result in [
      ``partition_count,
      ``partition_amgm,
      ``partition_sqrt,
      ``partition_ceiling,
      ``coordinate_rank_bound,
      ``supportedChecks_insert_finrank_le,
      ``local_system_nonzero_difference,
      ``interval_length_le_add_rank,
      ``affine_deletion_converse,
      ``marker_no_shift_overlap,
      ``exists_vandermonde_syndrome,
      ``clean_group_markers_eq,
      ``card_differing_payloads_le,
      ``variable_marker_code_bound,
      ``affine_deletion_achievability,
      ``affine_deletion_asymptotic,
      ``affine_rate_loss_liminf,
      ``unrestricted_rate_loss_limsup,
      ``strict_separation_small_delta
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
