import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Basic
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ProfileGeometry
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.OperationalModel
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SingleUserModel
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.BudgetAndFano
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridConverse
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SharpnessAndExamples
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SwapEntropy
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SingleUserStochastic
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SmallKeyLimit
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Theorem2Superposition
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridInequalities
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.StructuredBC
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ConicTensorization

/-!
# Covert Broadcast Square-Root Region — Entry Module & Axiom Guard

Kernel-verified Lean 4 formalization of every analytical theorem, proposition, lemma,
and example in `paper/covert-broadcast-square-root-region/main.tex`:

- **Lemma 1** (`Basic.lean`): `lemma1_lessNoisy_convex`, `lemma1_lessNoisy_nonneg`,
  `lemma1_moreCapable`.
- **Lemma 2** (`ProfileGeometry.lean`): `lemma2_divRatio_mono`,
  `lemma2_divRatio_uniform_bound`, `lemma2_caratheodory_four`, `lemma2_caratheodory_three`,
  `lemma2_divRatio_continuous`, `lemma2_GForm_coercive`, `lemma2_Rstar_convex`,
  `lemma2_Rdet_convex`, `lemma2_Rstar_downwardClosed`, `lemma2_Rdet_downwardClosed`,
  `lemma2_Rstar_compact`, `lemma2_Rdet_compact`, `lemma2_Rdet_rateTransferClosed`,
  `lemma2_Rstar_rateTransferClosed`.
- **Lemma 3** (`BudgetAndFano.lean`): `lemma3_budget`, `lemma3_FZ_upper`,
  `lemma3_F2_lower`, `lemma3_m1_F1_upper`, `lemma3_det_total_bound`.
- **Lemma 4** (`Lemma4Main.lean`, `Theorem5Jensen.lean`): `lemma4_backward_induction`,
  `lemma4_backward_induction_code`.
- **Theorem 1** (`HybridConverse.lean`): `theorem1_hybrid_telescope`,
  `theorem1_universal_weak_converse_achievable`, `theorem1_universal_weak_converse`.
- **Theorem 2** (`Theorem2Superposition.lean`): `theorem2_superposition_coding`,
  `theorem2_superposition_L2_zero`.
- **Theorem 3** (`SingleUserStochastic.lean`): `theorem3_converse`, `theorem3_exact`,
  `theorem3_keyless_of_strict`, `theorem3_det_binary_bound`, `theorem3_stoch_keyless_separation`,
  `theorem3_stoch_degraded_right_limit` (`SmallKeyLimit.lean`).
- **Theorem 4** (`Theorems4And5.lean`): `theorem4_deg_ln`.
- **Theorem 5** (`Theorems4And5.lean`, `Theorem5Jensen.lean`): `theorem5_ln_deg`,
  `theorem5_jensen_hybrid_code`.
- **Theorem 6** (`Theorem6Prop.lean`, `Theorem6Ord.lean`, `Theorem6DoublyDeg.lean`):
  `theorem6_proportional`, `theorem6_pointwise_ordered`, `theorem6_doubly_degraded`.
- **Theorem 7** (`ConicDuality.lean`, `Theorem7Conic.lean`): `slater_strong_duality`,
  `theorem7_conic_reduction`.
- **Proposition 1(1)** (`SharpnessAndExamples.lean`): `prop1_fisher_lessNoisy_iff`.
- **Proposition 2(1)** (`SharpnessAndExamples.lean`, `KPPMExpansion.lean`):
  `prop2_kppm_cone_nonneg`, `prop2_kppm_strict_neg`, `prop2_kppm_expansion`.
- **Proposition 3** (`SwapEntropy.lean`): `prop3_swap_obstruction_shannon`.
- **Examples 2 & 5** (`SharpnessAndExamples.lean`): `example2_tan_lee_converse`,
  `example2_tan_lee_refutation`, `example5_su_degraded_slope`.

Zero `sorry`, zero `admit`, zero custom `axiom` declarations.
-/

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

run_cmd do
  for result in #[
      ``lemma1_lessNoisy_convex, ``lemma1_lessNoisy_nonneg, ``lemma1_moreCapable,
      ``lemma2_divRatio_mono, ``lemma2_divRatio_uniform_bound,
      ``lemma2_caratheodory_four, ``lemma2_caratheodory_three,
      ``lemma2_divRatio_continuous, ``lemma2_GForm_coercive,
      ``lemma2_Rstar_convex, ``lemma2_Rdet_convex,
      ``lemma2_Rstar_downwardClosed, ``lemma2_Rdet_downwardClosed,
      ``lemma2_Rstar_compact, ``lemma2_Rdet_compact,
      ``lemma2_Rdet_rateTransferClosed, ``lemma2_Rstar_rateTransferClosed,
      ``lemma3_budget, ``lemma3_FZ_upper, ``lemma3_F2_lower,
      ``lemma3_m1_F1_upper, ``lemma3_det_total_bound,
      ``lemma4_backward_induction, ``lemma4_backward_induction_code,
      ``theorem1_hybrid_telescope, ``theorem1_universal_weak_converse_achievable,
      ``theorem1_universal_weak_converse,
      ``theorem2_superposition_coding, ``theorem2_superposition_L2_zero,
      ``theorem3_converse, ``theorem3_exact, ``theorem3_keyless_of_strict, ``theorem3_det_binary_bound,
      ``theorem3_stoch_keyless_separation, ``theorem3_stoch_degraded_slope,
      ``theorem3_stoch_degraded_right_limit,
      ``theorem4_deg_ln,
      ``theorem5_ln_deg, ``theorem5_jensen_hybrid_code,
      ``theorem6_proportional, ``theorem6_pointwise_ordered, ``theorem6_doubly_degraded,
      ``slater_strong_duality, ``theorem7_conic_reduction,
      ``Lstoch_eq_single_message_capacity,
      ``prop1_fisher_lessNoisy_iff, ``prop1_fisher_lessNoisy_iff_full_erasure_range,
      ``prop2_kppm_cone_nonneg_of_degraded, ``prop2_kppm_strict_neg, ``prop2_kppm_expansion,
      ``prop3_swap_obstruction, ``prop3_swap_obstruction_shannon,
      ``example2_tan_lee_converse, ``example2_tan_lee_refutation,
      ``example5_su_degraded_slope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
