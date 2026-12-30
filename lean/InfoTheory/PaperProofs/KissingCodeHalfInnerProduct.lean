import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Global
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LowDim
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.General
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LocalSharp
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.HighAcuteQuad
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Designs

/-!
# Spherical codes with inner products in `[-1,0] ∪ {1/2}` (paper proofs)

Entry module for the manuscript "Kissing codes with a single acute inner product 1/2".
Results (all in a finite-dimensional real inner product space `E`, `d = finrank ℝ E`):

* Lemma 1 `deg2_shell`; Lemma 2 `shell_projection`; Lemma 3 `cubic_shell`,
  `cubic_shell_bound`, eq. (10) `cubic_half`.
* Lemma 4 `cap_card_le_two_h`, `cap_axes`, `cap_transversal_card`;
  Proposition 1 `small_clique`; Proposition 2 `large_clique_bound`, `large_clique_eq`.
* Theorem 1 `local_bound`, `local_eq`; attainment `local_attain`.
* Corollary 1 (exact value for `n ≥ 15`) `local_exact`; the value `56` for `7 ≤ n ≤ 14` is a finite
  `E₈` computation certified by the exact-arithmetic script.
* Corollary 2 `shell_card_bound`, `shell_closure`, `shell_eq_iff`.
* Lemma 5 `charging`; Theorem 2 `global_max`, `global_max_euclid`.
* Theorem 3(3) `low_dim_bound` (its first conjunct is the printed statement).
* Theorem 4(1) `high_acute_quad` (via `clique_family_bound`); the older shell form `high_acute`,
  `high_acute_dominates` is kept as an auxiliary result.
* Eq. (5) `deg2_multi`; Theorem 4(2) `general_acute` (given `BDKS_Thm31`);
  Theorem 4(3) `multi_acute` (given `BDKS_Thm14`). The cited inputs are hypotheses, not axioms.
* Theorem 5(1) `subset_code`; Theorem 5(2) `block_code_plain`, `block_code3`, `block_code5`
  (generic form `block_code`); Theorem 5(3) `steiner_count`, `steiner_code3`, `steiner_code5`.
-/

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.deg2_shell,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_projection,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cubic_shell,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cubic_shell_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cubic_half,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_card_le_two_h,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_axes,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_transversal_card,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.small_clique,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.large_clique_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.large_clique_eq,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.local_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.local_eq,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_card_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_closure,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_eq_iff,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.charging,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.global_max,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.global_max_euclid,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.PhiB_code,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.card_PhiB,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.low_dim_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.high_acute,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.high_acute_dominates,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.deg2_multi,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.general_acute,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.multi_acute,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.BDKS_Thm31_dim_one,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.BDKS_Thm14_dim_one,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_ip_eq_one,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_card_le_rank,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_basis,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.bessel_quadratic,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cap_le_twelve,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.charging_abstract,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.shell_local,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.cubic_shell_bound_real,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.integral_root,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.local_attain,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.local_exact,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.unit_of_localCode,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.clique_family_bound,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.high_acute_quad,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.kVec_code,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.subset_code,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.block_code,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.block_code3,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.block_code5,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.steiner_count,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.steiner_code3,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.steiner_code5,
      ``InfoTheory.PaperProofs.KissingCodeHalfInnerProduct.block_code_plain] do
    let axioms ← Lean.collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on non-standard axiom {ax}"
