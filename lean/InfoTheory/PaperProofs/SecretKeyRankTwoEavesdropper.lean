import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Comparison
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ZeroRate
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ScalarConcavity
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.RankTwoCert
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ThreeBit
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ThreeBitUGA
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.WeakBias
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Necessity
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.PosteriorLineRank
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transport
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.BoundB1
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.GGKSense
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.CitedInputs
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transfer
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Prop1
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.NonActivation
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.MainTheorem
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.LatentBit
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ThreeBitSources
import InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

/-!
# An exact zero-rate test for secret-key agreement against rank-two eavesdroppers

Entry module for the paper `secret-key-rank-two-eavesdropper`. All capacity statements are
about Core's `secretKeyCapacity` (two-way public discussion; error `≤ ε`, combined
uniformity/secrecy `log₂|K| − H(K_A | Zⁿ, T) ≤ nε`, rate `log₂|K|/n ≥ R − ε`, all large `n`),
which is the paper's definition (1).

Paper-to-Lean map:
* Definition 1: `LessNoisyOn`, `IsDecoupling`, `IsCertificate`.
* Lemma 1: `secretKeyCapacity_le_of_lessNoisy`, `secretKeyCapacity_eq_zero_of_certificate`.
* Property (S3): `secretKeyCapacity_map_le`; local channels: `secretKeyCapacity_channel_le`.
* Lemma 4: `posteriorLine_of_rank_two`, `posteriorLine_unique`.
* Lemma 5: `pos_of_ggkPositive`.
* Proposition 1: `weakBias_of_zero`.
* Theorem 1: `theorem_one`; (ii) ⇒ (iii) `rankTwoTest_of_weakBias`, (iii) ⇒ (iv)
  `rankTwo_certificate`, (v) ⇒ (vi) `boundB1_eq_zero_of_certificate`.
* Remark 1, zero criterion for rank at most one: `rankOne_zero_iff`.
* Corollary 1: `corollary_one`, `binary_two_values`.
* Theorem 2: `secretKeyCapacity_prod_of_certificate`, `nonActivation_rankTwo`.
* Corollary 2: `corollary_two`, `corollary_two_symmetric`; PGR family: `pgr_threshold`.
* Corollary 3 (all sources of three bits): `threeBits_zero_iff`, `threeBits_intrinsic_zero_iff`,
  `threeBits_product`, `threeBits_bound_iff`, `threeBits_open`.
* Propositions 2–4: `threeBit_certificate`, `threeBit_secretKeyCapacity_eq_zero`,
  `threeBit_bound_information`, `threeBit_UGA_ge`.
* Proposition 5: `ivsk_tv_bound`, `ivsk_intrinsicInfo_ge`, `pgr_bound_ge` (under `Solutions`).

Published theorems that are assumed, never proved here, are the named propositions of `CitedInputs`,
bundled in `LiteratureInputs`: `GA_blocks`, `GA_publicMessage`, `GA_randomize`, `MW_oneWay`,
`GGK_theorem3`, `GGK_corollary1`, `GA_boundB1`. They appear as explicit hypotheses. Only
`theorem_one` and `theorem_one_line` assume `GA_boundB1`; the other results that need the converse
assume the six inputs of `NecessityInputs`.
-/

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

run_cmd do
  for result in [
      ``lessNoisyOn_column,
      ``skrHC_mono,
      ``isDecoupling_rankOne,
      ``secretKeyCapacity_eq_zero_of_certificate,
      ``concaveOn_entropy_gap,
      ``column_le_of_concave,
      ``RankTwoTest.step6,
      ``rankTwo_certificate,
      ``secretKeyCapacity_eq_zero_of_test,
      ``threeBit_test,
      ``threeBit_certificate,
      ``threeBit_secretKeyCapacity_eq_zero,
      ``threeBit_bound_information,
      ``threeBit_UGA_ge,
      ``step_one,
      ``rankTwoTest_of_weakBias,
      ``exists_posteriorLine,
      ``posteriorLine_of_rank_two,
      ``posteriorLine_unique,
      ``secretKeyCapacity_le_of_lessNoisy,
      ``secretKeyCapacity_map_le,
      ``boundB1_nonneg,
      ``boundB1_eq_zero_of_certificate,
      ``one_le_perfectBit,
      ``ggkPositive_of_pos,
      ``GA_blocks_one,
      ``GA_publicMessage_const,
      ``GA_randomize_unit,
      ``MW_oneWay_perfectBit,
      ``GGK_theorem3_perfectBit,
      ``GGK_corollary1_bitAndNoise,
      ``GA_boundB1_of_certificate,
      ``secretKeyCapacity_code_le,
      ``pos_of_ggkPositive,
      ``secretKeyCapacity_channel_le,
      ``ggkPositive_of_violation,
      ``weakBias_of_zero,
      ``lessNoisy_prod,
      ``secretKeyCapacity_le_prod,
      ``decoupled_prod_le,
      ``secretKeyCapacity_prod_of_certificate,
      ``theorem_one_line,
      ``theorem_one,
      ``rankOne_zero_iff,
      ``certificate_of_zero,
      ``nonActivation_rankTwo,
      ``corollary_one,
      ``binary_two_values,
      ``corollary_two,
      ``corollary_two_symmetric,
      ``pgr_threshold,
      ``zero_iff_test,
      ``two_values_test_iff,
      ``threeBits_test_iff,
      ``threeBits_zero_of_test,
      ``threeBits_zero_iff,
      ``threeBits_intrinsic_eq_zero,
      ``threeBits_intrinsic_pos,
      ``threeBits_intrinsic_zero_iff,
      ``threeBits_product,
      ``threeBits_bound_iff,
      ``threeBits_open,
      ``InfoTheory.Solutions.IntrinsicVsSecretKeyGap.ivsk_tv_bound,
      ``InfoTheory.Solutions.IntrinsicVsSecretKeyGap.ivsk_intrinsicInfo_ge,
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEve_intrinsicInfo_ge,
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.pgr_bound_ge] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
