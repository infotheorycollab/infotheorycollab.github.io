import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.Defs
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ScalarEstimates
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ZChannelOpt
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.BiasedComparison
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.FixedCompDual
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.UniversalCoding
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ListConverse
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.KrawtchoukBound
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.RevealConverse
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.LowRateEquality

/-!
# Reliability Function and Sphere-Packing Equality for a Compound BSC/Z-Channel

Entry module re-exporting all formalized analytical theorems, lemmas, and worked-example
certificates from `paper/compound-bsc-z-reliability/main.tex`, together with a standard-axiom
audit checking that every exported theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Paper-to-Lean Declaration Map
- **Theorem 1** (High-rate compound reliability & biased Gallager comparison):
  `InfoTheory.PaperProofs.CompoundBscZReliability.theorem1_high_rate_compound_reliability`
- **Theorem 2** (Low-rate equality, straight-line continuation, isolated sphere-packing contact, strict gap):
  `InfoTheory.PaperProofs.CompoundBscZReliability.theorem2_low_rate_isolated_contact`
- **Lemma 1** (Reverse pair bound via surviving-ones reveal process, Appendix B):
  `InfoTheory.PaperProofs.CompoundBscZReliability.lemma1_reverse_pair_bound`
- **Lemma 2** (Krawtchouk threshold distance-polynomial bound, Appendix C):
  `InfoTheory.PaperProofs.CompoundBscZReliability.lemma2_krawtchouk_bound`
- **Maximal-error extension** (Simultaneous maximal-error achievability over the cleaner family):
  `InfoTheory.PaperProofs.CompoundBscZReliability.maximal_error_cleaner_family_extension`
- **Section I worked example (`b = 16/25`, `p_* = 1/5`)**:
  `InfoTheory.PaperProofs.CompoundBscZReliability.section1_example_16_25`
- **Key supporting results**:
  - Non-degradedness of `{Z_b, B_p}`: `non_degraded_bsc_zChannel`
  - Strict biased-input comparison (eq. (2)): `E0_bsc_gt_zChannel`
  - Fixed-composition duality & `E_rc = max (A(ρ) - ρ R)`: `E_rc_eq_max_A`
  - Random-coding achievability: `E_rc_le_E_minus`
  - Compound sphere-packing converse: `E_plus_le_S_bound`
  - Capacity converse above `C_Z`: `capacity_converse_above_CZ`
  - Pairwise energy chain (eq. (8)): `pairwise_energy_chain`
  - Plotkin–Jensen energy bound (eq. (10)): `plotkin_jensen_F_z`, `F_plus_le_half_d_sub_R`
  - Prefix–suffix splitting inequality: `zChannel_prefix_suffix_splitting`
  - Appendix A scalar estimates (eq. (9)): `rRate_lt_0207_x`, `dParam_bounds`,
    `rRate_lt_half_x_le_tB_lt_tZ`, `a_sub_r_div_T_gt_0182`, `exists_eta_reveal`
-/

run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.CompoundBscZReliability.theorem1_high_rate_compound_reliability,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.theorem2_low_rate_isolated_contact,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.lemma1_reverse_pair_bound,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.lemma2_krawtchouk_bound,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.maximal_error_cleaner_family_extension,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.section1_example_16_25,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.non_degraded_bsc_zChannel,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.E0_bsc_gt_zChannel,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.E_rc_eq_max_A,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.E_rc_le_E_minus,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.E_plus_le_S_bound,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.capacity_converse_above_CZ,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.pairwise_energy_chain,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.plotkin_jensen_F_z,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.F_plus_le_half_d_sub_R,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.zChannel_prefix_suffix_splitting,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.rRate_lt_0207_x,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.dParam_bounds,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.rRate_lt_half_x_le_tB_lt_tZ,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.a_sub_r_div_T_gt_0182,
      ``InfoTheory.PaperProofs.CompoundBscZReliability.exists_eta_reveal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
