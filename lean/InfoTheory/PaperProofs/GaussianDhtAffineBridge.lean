import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianScaling
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.WaterFilling
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ZeroRate
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ScalarGeometry
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Consequences
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddWatanabe

/-! # Additivity of the type-II exponent for independent components

Main results for finite alphabets: `expo_prod` (additivity for components in three classes),
`expo_prod_binary` (every product of full-support binary sources), `critical_rate` (two doubly
symmetric binary sources), with the finite-block converse `Sys.block_bound` and the partial swap
`Sys.swap`, which use no cited input. The only cited inputs are the lower bounds of Han and of
Shimokawa, Han and Amari, `HanFinite` and `ShaLowerBound`; each speaks about one arbitrary source.
`marginalReduction` (no cited input) reduces the problem to equal marginals, and `binaryStronger`
proves achievability for binary sources with a stronger alternative.

Main results for Gaussian components with opposite correlations: `parallel_exponent`,
`parallel_finite_block_converse` and `tad_exponent`, with the cited input `HanLowerBound` for
achievability. The file also keeps earlier components of the affine bridge. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The first affine-bridge inequality for the actual Gaussian block
channels. The probability measure `pm` is the message law and `px`
gives the shared conditional input law. -/
theorem gaussian_block_kl_le_mean_transportCost {n : ℕ} {M : Type*} [MeasurableSpace M]
    (pm : Measure M) [IsProbabilityMeasure pm] (px : Kernel M (Fin n → ℝ)) [IsMarkovKernel px]
    (a b : ℝ) :
    let p := gaussianBlockKernel n a (1 - a ^ 2).toNNReal
    let q := gaussianBlockKernel n b (1 - b ^ 2).toNNReal
    (1 / (n : ℝ≥0∞)) * klDiv (pm ⊗ₘ (p ∘ₖ px)) (pm ⊗ₘ (q ∘ₖ px)) ≤
      (1 / (n : ℝ≥0∞)) * (∫⁻ m, transportCost (px m) ((p ∘ₖ px) m) q ∂pm) := by
  intro p q
  exact mul_le_mul_right (klDiv_le_mean_transportCost pm px (p ∘ₖ px) q) _

run_cmd do
  for result in #[``blockGaussianLaw, ``gaussianBlockKernel, ``gaussianBlockKernel_apply,
      ``blockRescale, ``blockGaussianLaw_rescale,
      ``correlation_block_rescale, ``alternative_block_becomes_heat_kernel, ``klDiv_rescale_observation,
      ``klDiv_common_marginal_eq_lintegral, ``transportCost,
      ``klDiv_le_transportCost, ``klDiv_le_mean_transportCost, ``gaussian_block_kl_le_mean_transportCost,
      ``gaussianHanValue, ``hasDerivAt_gaussianHanValue_tad, ``tadWaterRate_optimal,
      ``existsUnique_tadWaterLevel, ``gaussianTad_waterFilling, ``bridge_zeroRate_ratios,
      ``bridgeCovariance_stationary, ``gaussianHanValue_antidiagonal,
      ``hasDerivAt_gaussianHanValue, ``gaussian_scalar_rate_parameter,
      ``map_condScore, ``exp_neg_letterInfo_le, ``gaussian_epi_klDiv, ``klDiv_pushLast_corrKernel_le,
      ``map_scoreKernel, ``klDiv_scoreKernel_le, ``klDiv_secondHop_le, ``exists_letterRelay,
      ``sum_infoSeq, ``klDiv_block_le, ``hasDerivAt_gaussianHanValue_exp, ``exists_multiplier,
      ``sum_tangent_le, ``klDiv_message_le, ``accept_mul_log_le, ``parallel_converse,
      ``hanLowerBound_instance, ``gaussianHan_le_klDiv, ``klDiv_testChannel, ``detAchievable_prod,
      ``scalar_achievable, ``parallel_exponent, ``parallel_finite_block_converse, ``tad_exponent,
      ``reversed_exponent, ``DetAchievable.map_equiv,
      ``step_le, ``otc_mix_le, ``otc_sub_nent_mix_le, ``Sys.swap, ``Sys.block_bound,
      ``Sys.single_bound, ``Sys.split_bound, ``Sys.klDiv_received, ``le_of_randAchievable,
      ``hanFinite_instance, ``shaLowerBound_instance, ``DetAchievable.share,
      ``DetAchievable.of_forall_rate, ``marginalReduction, ``hanVal_le_cost, ``split_mem,
      ``ShaLowerBound.closed, ``ShaLowerBound.binning, ``binaryStronger, ``HanFinite.closed,
      ``convex_achievable, ``prod_le_div, ``expo_prod, ``receiver_le, ``classO_binary,
      ``classify, ``exists_rescale, ``expo_prod_binary, ``otc_dsb_le, ``rate_ge, ``critical_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
