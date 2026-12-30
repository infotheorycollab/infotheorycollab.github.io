import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Growth
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Exponential
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Thresholds

/-!
# Correctness ceilings and exponential thresholds for adaptive binary LDCs

Paper results for locally-decodable-codes-constant-query.

* Lemmas 1–3: perIndex and allIndices, prior, singletonEnergy and singletonCount.
* Proposition 1: adversary with modeA or modeB. Errors are measured in Hamming
  distance and all correlation events include the empty monomial for the bias.
* Theorems 1–2: twoQuery and threeQuery, twoCeiling and threeCeiling,
  cutoffGrowth, threeLevel_sat and hadamard_tight.
* Lemma 4 and Theorem 3: matchingBound, nonlinearFour and nonlinearExponential.
* Lemma 5 and Theorem 4: lem_linear_cover, linearFour, linearExponential
  and hashBarrier. The threshold calculations use bias_lip, exists_interior,
  strictImprovement, crossOver and root4_data.

Each bit has sign +1 for false and −1 for true. Finite laws describe the
randomized adversaries, while the adaptive decoder uses a finite probability
vector over trees. The statements are bounds in the high-correctness regime.
-/

set_option maxHeartbeats 1600000 in
open Lean InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery in
run_cmd do
  for nm in #[
      -- Adversary
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.midpoint_comm,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Guarantees.le_one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.adversary,
      -- Averages
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.congr,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.neg,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.sub,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.mul,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.div,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.ge,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.bound,
      -- Barrier
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.allFlip_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hashNoise_all,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.parityExpand,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.parityRecovery,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hashParity,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hashBarrier,
      -- Bernoulli
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.prodBernWeight_nonneg,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sum_prodBernWeight_mul_prod,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sum_prodBernWeight,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.signsOf_prod,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.signsOf_mean,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.signsOf_pair,
      -- Budget
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.slope_abs,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.cost_formula,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.cost_var,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.avg_cost,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.cost_centered,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.raw_centered,
      -- Cancellation
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.multiplier_le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.cancel,
      -- CeilingTools
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cap_small,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cap_large,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.outside_bad,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cap_bad,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.ceiling_of_count,
      -- Ceilings
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.countAbove,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.twoQuery,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.threeQuery,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.threeLevel_sat,
      -- Choose
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.usefulFirst,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.usefulSecond,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.blend,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.usefulNoise,
      -- Coefficients
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.weight_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_adjust,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_shifted,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.coeff_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.shifted_single,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.largeCoeff,
      -- Comparison
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mono_masked,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cleanTest_moment,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cleanTest_bound,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.transfer,
      -- Conditioned
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.condition_congr,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.condition_translate,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.uniformLaw_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.freeFactor,
      -- Count
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.large_count,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.singletonBound,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.singletonCount,
      -- Cover
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.lem_linear_cover,
      -- Decoder
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bitSign_false,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bitSign_true,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bitSign_mul_self,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bitSign_sq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_bitSign,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bitSign_xor,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.indicator_eq_bitSign,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hammingDist_self,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hammingDist_comm,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.RandAdaptiveDecoder.successProb_nonneg,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.RandAdaptiveDecoder.successProb_le_one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.RandAdaptiveDecoder.successProb_eq_bitSign,
      -- DecoderBound
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.good_iff,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.successReply,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.decoderBound,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.errorBound,
      -- Differences
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cosh_le_exp_half_sq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mcdiarmid_mgf_le,
      -- Drift
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.drift_scalar,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.drift,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.budget_mean,
      -- Dyadic
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.dyadic_bounds,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.dyadic_pos,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.dyadic_mono,
      -- Exponential
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.ofAffine,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.linearExponential,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.nonlinearExponential,
      -- Fair
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Quiet.bias,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Quiet.small,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Small.symm,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Small.one,
      -- Free
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.twiceZero,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sumZero,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Independent.linear,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Independent.extend,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.FreeAt.mono,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.FreeAt.ne,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.FreeAt.independent,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.atZero,
      -- Growth
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.capScale,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.cutoffGrowth,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.twoCeiling,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.threeCeiling,
      -- Hadamard
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.readPair_eval,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.parity_sign,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.pair_reads,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hadamard_pair,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.hadamard_tight,
      -- Hamming
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.miss_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.errors_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mask_le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.miss_mean,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.miss_pair,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.errors_var,
      -- Indices
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.success_pair,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.perIndex,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.allIndices,
      -- LabelEntropy
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.binEntBit_ge_two_min,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifEntropyBit_le_logb_card,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifCondEntropyBit_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifCondEntropyBit_mono,
      -- LinearBudget
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.two,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.mean,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.variance,
      -- LinearFour
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.maskedLight,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.maskedAvoids,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.linearFour,
      -- LinearRepair
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.repair,
      -- LinearUpper
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.score_bound,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.twoAbs,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.D4_nonneg,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.tree,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.decoder,
      -- Lipschitz
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mass_le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mass_diff,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.bias_lip,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.psi_loss,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.exists_interior,
      -- Matching
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.refinedCover,
      -- Minimal
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.minimal_of_split,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.minimal_of_erase,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Avoids.mono,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Avoids.free,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Avoids.minimal,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.freeProd,
      -- Mixed
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.comm,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_level,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.mixed_swap,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.response_swap,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.response_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.response_diff,
      -- Moments
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.div_nonneg_prior,
      -- Noise
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.abs_mixed,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.noise_moment,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.noisyTree,
      -- Nonlinear
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.matchingBound,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.theta4_loss,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.smallBlock,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.nonlinearFour,
      -- Offset
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.offsetTriple,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.offsetQuad,
      -- Orthogonality
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.char2_add,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.char2_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.orthogonal,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.reduceLabels,
      -- Overflow
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.conditional_ge,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.pointwise_overflow,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.MixParams.repair,
      -- Parameters
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.layer_order,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.parity_cost,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.parity_high,
      -- Prior
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.biasEnergy_nonneg,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_meanVec_le_one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.biasEnergy_le_one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.biasEnergy_partition_decomp,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.binEntNat_le_log_two,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.col_cov_sq_sum_le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.lem_prior_part2,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.prior,
      -- Projection
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_sum_cov,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.var_projection,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.var_subset,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.thin_side,
      -- Quotient
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.lem_linear_quotient,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifEntropyBit_comp_equiv,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifEntropyBit_subsingleton,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifEntropyBit_chain_rule,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.unifCondEntropyBit_sum_update_le,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.zmod2_cases,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.linearIndepOn_singleton_zmod2,
      -- Realizes
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Realizes.errors,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.realizeQuotient,
      -- Score
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.score_add,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.score_scale,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.score_monomial,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Useful.mono,
      -- Shift
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.shiftBound,
      -- Singletons
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.exp_rademacher,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.exp_abs_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.corr_sum_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.singletonEnergy,
      -- Slices
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sides,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sumSides,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.balanced,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.sideAverage,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.fair_bias,
      -- Thresholds
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.root4_data,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.highBias,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.crossOver,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.strictImprovement,
      -- TraceBound
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.isSignedPartialPerm_one,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.isSignedPartialPerm_mul,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.trace_le_of_isSignedPartialPerm,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.rademacher_matching_max_le,
      -- TraceCount
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.oddDoubleFact_mul_two_pow_mul_fact,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.oddDoubleFact_le_stirling,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.exp_le_sqrt_two_mul_one_add,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.card_even_mult_tuples_le,
      -- Transfer
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.abs_monoSign,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.toggle,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.LinearTest.split,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.four_halves,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.LinearTest.parityTree,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.LinearTest.tree,
      -- TwoPoint
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.twoPoint_range,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.meanAtom,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.meanTwoPoint,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.jointAtom,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.pointTriple,
      -- Useful
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.usefulOffset,
      -- Variance
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.center,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_eq,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.optimal,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_add,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_iter,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_total,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_sum,
      ``InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery.Law.var_diagonal] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{nm} depends on unexpected axiom {ax}"
