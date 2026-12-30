import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cascade
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallBall
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.FixedThreshold
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Screening
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Gram
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.ScoreLaw
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.TailCount
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.NullBudget
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Drift
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cleanup
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Achievability
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Corollary
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Dyadic
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Converse
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallSupportRecovery
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.FixedSupport
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.CountedSearch
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Constants
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.AlgorithmClass

/-! Paper proofs for the sparse-regression adaptive screening threshold.

* Lemma 1: `gram_concentration`, `gram_radii`, `gram_offDiagonal`.
* Proposition 1: `conditional_score_factorization`, `score_uniform_approx`, `tail_count_uniform`.
* Lemma 2: `expected_false_selections_lt`, `false_selection_budget`.
* Lemma 3: `residual_shrinkage`, `score_drift`.
* Lemma 4: `cascadeIncrement_min`, `cascadeIncrement_pos`, `cascade_escape`, `cascade_stalls_at_lambert`.
* Lemma 5: `cleanup_recovery`.
* Theorem 1: `achievability`, `screening_rounds`, `algorithmOne_runtime`.
* Corollary 1: `polynomial_sparsity`.
* Lemma 6: `dyadic_operator_norm`, `dyadicConstant_summable`, `dyadicConstant_mem`.
* Theorem 2: `cascadeParameter_subcritical`, `critical_cascade_stalls_at_lambert`, `oracle_batch_converse`; Algorithm 1 belongs to the class: `algorithmOne_in_class`,
  `algorithmOne_stalls`.
* Lemma 7: `gaussian_smallBall`.
* Theorem 3: `small_support_recovery`, `enumeration_runtime`, `fixed_support_threshold`,
  `exhaustive_runtime`, `fixed_support_converse_limsup`.
* Table of constants: `criticalConstant_mem`, `inv_e_mem`, `table_c`, `table_H`, `table_escape`, `table_stall`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for required in [``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.gram_concentration,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.conditional_score_factorization,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.score_uniform_approx,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.tail_count_uniform,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.false_selection_budget,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.residual_shrinkage,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.score_drift,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.cascade_escape,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.cascade_stalls_at_lambert,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.cleanup_recovery,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.achievability,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.screening_rounds,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.algorithmOne_runtime,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.polynomial_sparsity,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.dyadic_operator_norm,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.dyadicConstant_mem,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.oracle_batch_converse,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.gaussian_smallBall,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.small_support_recovery,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.enumeration_runtime,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.fixed_support_threshold,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.fixed_support_converse_limsup,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.exhaustive_runtime,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.gram_offDiagonal,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.algorithmOne_stalls,
      ``InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold.table_stall] do
    for dependency in ← collectAxioms required do
      unless allowed.contains dependency do
        throwError "{required} depends on disallowed axiom {dependency}"
  -- every exported theorem of the paper namespace
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
  logInfo m!"axiom guard passed for {count} theorems"
