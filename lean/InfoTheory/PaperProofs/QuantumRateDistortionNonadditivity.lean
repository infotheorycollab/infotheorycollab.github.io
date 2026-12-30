import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeDamping
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeCurvature
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopyWitness
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Lemma2
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBellThm
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.HighDistortion

/-!
# Exact one-copy entanglement of purification, nonadditivity, and unbounded blocklength
# in quantum rate–distortion

Entry module.  Paper-to-Lean map (the paper's numbering):

* Proposition 1 (amplitude-damping achievability): `E1_le_dampingCurve`, `avgDist_ad`, `S_ad`,
  `amplitudeDamping_at_distortion`.
* Lemma 1: `overlap`, `slice_bound`, `Smat_adj_bound`, `first_weight_bound`, `conv_facts`
  (fields `fw`, `grp`, `minent`), `tail_split`, `min_split`, `two_mul_le_binaryEntropy`,
  `two_mul_le_neg_log2`.
* Lemma 2: `lemma2_part1`, `lemma2_part2`, `dual6`, `dual7` (and `conv_facts` fields `d6`, `d7`).
* Theorem 1 / Corollary 1: `thm1`, `cor1` (given the cited `DHWAchievability`).
* Theorem 2: `thm2_part1`, `thm2_part2`, `thm2_half_values`.
* Theorem 3: `thm3_threshold`, `thm3_part1` (given `DHWAchievability`), `thm3_part2`.
* Theorem 4: `thm4`, `thm4_Ep`, `thm4_purif`, `tauNB_bounds`.
* Theorem 5: `thm5`, `thm5_no_fixed_K` (given `DHWAchievability` and `RQConvexity`).
* Theorem 6: `E1_half_ge` (part 1), `RQ_half_le_measure` (part 2), `line_le_E1`,
  `one_sub_h_12_25`, `high_distortion_separation` (part 3).  No cited input: the classical
  rate–distortion theorem is `InfoTheory.Bridge.rateDistortion_achievability`, and
  `rd_halfP_le` evaluates the test channel `BSC(δ)`.

Cited inputs (`Support/CitedInputs.lean`) enter only as explicit hypotheses:
`DHWAchievability` (Datta–Hsieh–Wilde, IEEE TIT 2013, Thm. 5, achievability half) and
`RQConvexity` (Wilde–Datta–Hsieh–Winter, IEEE TIT 2013, Remark 5), each with a proved instance on
the pure source (`DHWAchievability_pure`, `RQConvexity_pure`).
-/

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

run_cmd do
  for result in #[``amplitudeDamping_fidelity, ``amplitudeDamping_output,
      ``amplitudeDamping_at_distortion, ``biasFunction_strictMono, ``exists_biasThreshold,
      ``log_scaled_bounds, ``log_two_certificate, ``dampingCurve_hasDerivAt,
      ``dampingSlope_hasDerivAt, ``dampingCurvatureNumerator_strictMono,
      ``dampingCurvatureNumerator_zero, ``twoCopy_amplitudeDamping_witness,
      ``twoCopy_amplitudeDamping_rate_bound,
      ``DHWAchievability_pure, ``RQConvexity_pure, ``RQ_pure,
      ``E1_le_dampingCurve, ``avgDist_ad, ``S_ad,
      ``overlap, ``slice_bound, ``Smat_adj_bound, ``first_weight_bound, ``conv_facts,
      ``tail_split, ``min_split, ``two_mul_le_binaryEntropy, ``two_mul_le_neg_log2,
      ``weighted_cauchy, ``lemma2_part1, ``lemma2_part2, ``dual6, ``dual7,
      ``converse_purif, ``dampingCurve_le_E1, ``thm2_part1, ``thm2_part2, ``Qp_pos,
      ``thm2_half_values, ``h_q_3_10_bounds, ``E1_half_3_10, ``E2_half_le, ``E2_half_3_10, ``thm1, ``cor1,
      ``E2_le_twoP, ``dampingCurve_convex, ``thm3_threshold, ``thm3_part1, ``thm3_part2,
      ``excess_bound, ``entropy_excess, ``Hw_lower, ``tauNB_bounds, ``thm4_purif, ``thm4,
      ``thm4_Ep,
      ``union_bound, ``bellOv_ge, ``avgDist_idChan, ``Ep_lower_k, ``RQ_half_le, ``thm5,
      ``thm5_no_fixed_K,
      ``copyFid_rk1, ``copyFid_code, ``avgDist_code, ``mutualInfo_bscQ, ``rd_halfP_le,
      ``achievable_measure, ``RQ_half_le_measure, ``converse_half_purif, ``E1_half_ge,
      ``binaryEntropy_ge_lin, ``piece_bound, ``line_le_E1, ``one_sub_h_12_25,
      ``high_distortion_separation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
