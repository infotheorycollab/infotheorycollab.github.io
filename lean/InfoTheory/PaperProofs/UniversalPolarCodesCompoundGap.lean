import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.TwoChannel
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Surprisal
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Concentration
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.FlagRigidity
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.UniversalConverse
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Exponent

/-!
# Unchained polar codes over a compound BSC/BEC pair: optimal kernel-size exponent

Guarded entry module for `paper/universal-polar-codes-compound-gap/main.tex`.
Every numbered result of the paper (numbering as printed):

- **SC model, general finite BMS channels:** plain SC decoding with standard
  (context-independent) or arbitrary tie-breaking; sequential block error
  equals the genie-coupled one (`seqError_iff_genieError`,
  `seqBlockError_eq_blockError`); the compound rate `R_G(F)` (`compoundRate`).
- **Proposition 1(1), tensor recursion:** `tensorEntropy_descend`.
- **Proposition 1(2), depth-`k` converse (standard ties):**
  `tensorEntropy_le_of_blockError_le` (Fano at information indices),
  `compoundRate_le_depth`, `compoundRate_le_depth_iSup`,
  `capacity_sub_compoundRate_ge`, `prefix_converse`.
- **Union bound (arbitrary ties):** `seqBlockError_le_sum_entropy`.
- **Proposition 1(3), polarizing limit:** `compoundRate_eq_of_polarizing`
  (finite families), `tendsto_halfMeanAbsGap` (two channels), from the cited
  input `KSUTheorem9` (Korada–Şaşoğlu–Urbanke, Thm. 9), taken as a hypothesis;
  `ksuTheorem9_extremal` proves its conclusion at perfect and useless channels.
- **Lemma 1, universal binary-surprisal log-MGF** (any finite-output
  binary-input channel): `surprisal_tail`, `surprisal_centered_tail`,
  `surprisal_logMGF_le`.

- **Lemma 2, flagged-mixture interpolation** (Lean names `lemma5_*`), on the four-label
  model of `S = BSC`, `Q_u`, `E = BEC` and `W_θ = (1-θ) S + θ Q_u` for any
  binary linear code: the code entropy derivative `hasDerivAt_condEnt`, the
  single-use gain `gain_SQ_ge` (paired power series `fb_cross_ge`), the
  bound `lemma5_deriv` (`D' ≤ -κ A`) and the ordering `lemma5_order`
  (`H_E ≤ H_{W_θ} ≤ H_S`).
- **Lemma 3, extrinsic concentration and transfer to `W_{1/2}`** (Lean name
  `lemma6`):
  `softness_bound` (`a_i(1-a_i) ≤ M A`), `secondMoment_deriv`
  (`|a_i'| ≤ M A`) and `lemma6` (`a_i(1/2)(1-a_i(1/2)) ≤ 3 M Δ / κ`), from
  the cited input `EfronStein` (Efron–Stein 1981; Boucheron–Lugosi–Massart
  2013, Thm. 3.1), taken as a hypothesis; `efronStein_one` proves its
  conclusion for one coordinate.
- **Lemma 4, parity counting:** `ParityCount.parity_step` (two coordinates
  cannot both turn from unknown to known in one parity step), from the
  two-bit table bounds `ParityTable.pairMass_le` (`χ²` two-cell bound),
  `ParityTable.two_tables` (MAP cells) and the slice bounds
  `ParityCount.secMom_ge`, `ParityCount.errI_le`.
- **Theorem 1(1), flag rigidity:** `FlagRigidity.flag_rigidity` (every full
  flag not made of coordinate subspaces has a prefix code with
  `I(X; Y_E) - I(X; Y_S) ≥ κ ε / (6 M)`, nats), with the coordinate values
  `secMom_unit`, `secMom_fixed`, `secMom_pair` and the linear algebra
  `index2_of_finrank`, `coord_trichotomy`.

- **Theorem 1(2), universal converse:** `UniversalConverse.universal_converse`,
  for the actual channels `BSC(p)` and `BEC(h₂(p))`: the prefix identity
  `PrefixIdentity.condEnt_prefixCode`, trivial flags
  `PrefixIdentity.child_entropy_of_trivial` and
  `UniversalConverse.compoundRate_trivial`.

- **Lemma 5, the `2D` profile bound** of the causal Toeplitz map, for every
  realization and every channel, in the noise domain (`NoiseEntropy.Hc`):
  (1) `Toeplitz.F_succ_le_bits`, `Toeplitz.F_succ_le_column`,
  (2) `Toeplitz.stream_monotone`, (3) `Toeplitz.stream_prefix_ge` (from
  `Toeplitz.J_ge`), (4) `Toeplitz.stream_profile`; the kernel itself is
  `Toeplitz.exists_kernel`, with `Toeplitz.child_entropy_stream` and
  `Toeplitz.profile_bound` for its synthetic channels.
- **Lemma 6:** (1) `Toeplitz.DG_le_bsc`, from Mrs. Gerber's lemma (proved in
  `InfoTheory.Bridge.MrsGerber`); (2) `Toeplitz.EB_DG_le_dnorm`, from the
  collision bound `Toeplitz.collision_le` and the walk bound
  `WalkMax.Ex_logb_LS_le`.
- **Theorem 2, Toeplitz achievability:** `Toeplitz.toeplitz_achievability`
  (arbitrary ties, printed constants; hypothesis `KSUTheorem9`).
- **Theorem 3, exponent one:** `Exponent.exponent_one` (part 1),
  `Exponent.theta_of_goodRadix`, `Exponent.theta_rational`,
  `Exponent.theta_ae` (part 2), for every finite family containing the pair
  `{S, E}` (`Exponent.pair_family` for the pair itself). Part 1 uses the cited
  input `WeylPolynomial` (Weyl 1916), taken as a hypothesis;
  `weylPolynomial_linear` proves its conclusion for linear polynomials.

The cited hypotheses are `KSUTheorem9`, `EfronStein` and `WeylPolynomial`.
-/

open Lean InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap in
run_cmd do
  for result in [
      -- SC model
      ``seqError_iff_genieError,
      ``seqBlockError_eq_blockError,
      ``standardDecoder_isStandard,
      ``IsStandardSC.eq_rule,
      ``uniformBitError_eq_min,
      ``uniformBitError_le_blockError,
      -- Proposition 1(1)
      ``InfoTheory.Solutions.PolarCodeScalingExponent.tensorEntropy_descend,
      -- Proposition 1(2)
      ``tensorEntropy_le_binaryEntropy_bitError,
      ``tensorEntropy_le_of_blockError_le,
      ``compoundRate_le_depth,
      ``compoundRate_le_depth_iSup,
      ``capacity_sub_compoundRate_ge,
      ``prefix_converse,
      -- Union bound
      ``seqBlockError_le_sum_entropy,
      -- Proposition 1(3)
      ``ksuTheorem9_extremal,
      ``maxEntMean_monotone,
      ``tendsto_maxEntMean,
      ``compoundRate_le_one_sub_iSup,
      ``compoundAchievable_of_polarizing,
      ``compoundRate_eq_of_polarizing,
      ``tendsto_halfMeanAbsGap,
      -- Lemma 1
      ``surprisal_tail,
      ``surprisal_centered_tail,
      ``surprisal_logMGF_le,
      -- Lemma 2
      ``BinaryF.hasSum_fb,
      ``BinaryF.fb_cross_ge,
      ``BinaryF.fb_cross_one,
      ``Interp.hasDerivAt_condEnt,
      ``Interp.gain_SQ_ge,
      ``Interp.gain_QE_nonneg,
      ``Interp.lemma5_deriv,
      ``Interp.lemma5_order,
      -- Lemma 3
      ``efronStein_one,
      ``LocalPair.local_lower,
      ``LocalPair.local_upper,
      ``Charge.charge_upper,
      ``Charge.charge_lower,
      ``Charge.deriv_term_abs,
      ``Concentration.var_bound,
      ``Concentration.softness_bound,
      ``Concentration.secondMoment_deriv,
      ``Concentration.lemma6,
      -- Lemma 4
      ``ParityTable.pairMass_le,
      ``ParityTable.two_tables,
      ``ParityTable.tQ_div_le,
      ``ParityCount.cellT_split,
      ``ParityCount.FS_mass,
      ``ParityCount.secMom_ge,
      ``ParityCount.errI_le,
      ``ParityCount.parity_step,
      -- Theorem 1(1)
      ``FlagRigidity.secMom_unit,
      ``FlagRigidity.secMom_fixed,
      ``FlagRigidity.secMom_pair,
      ``FlagRigidity.index2_of_finrank,
      ``FlagRigidity.coord_trichotomy,
      ``FlagRigidity.dichotomy,
      ``FlagRigidity.flag_rigidity,
      -- Theorem 1(2)
      ``PrefixIdentity.condEnt_prefixCode,
      ``PrefixIdentity.child_entropy_of_trivial,
      ``UniversalConverse.gapSE_prefixCode,
      ``UniversalConverse.compoundRate_trivial,
      ``UniversalConverse.universal_converse,
      -- Lemma 5
      ``Toeplitz.Hc_blk_cols,
      ``Toeplitz.F_succ_le_bits,
      ``Toeplitz.F_succ_le_column,
      ``Toeplitz.stream_monotone,
      ``Toeplitz.J_ge,
      ``Toeplitz.stream_prefix_ge,
      ``Toeplitz.stream_profile,
      ``Toeplitz.exists_kernel,
      ``Toeplitz.child_entropy_stream,
      ``Toeplitz.profile_bound,
      -- Lemma 6
      ``Toeplitz.prefix_entropy_ge,
      ``Toeplitz.DG_le_bsc,
      ``Toeplitz.collision_le,
      ``WalkMax.Ex_max_le,
      ``WalkMax.Ex_logb_LS_le,
      ``Toeplitz.EB_DG_le,
      ``Toeplitz.EB_DG_le_dnorm,
      -- Theorem 2
      ``Toeplitz.one_step,
      ``Toeplitz.Err_le,
      ``Toeplitz.toeplitz_achievability,
      -- Theorem 3
      ``weylPolynomial_linear,
      ``Weyl.av_tendsto,
      ``Weyl.exists_radix,
      ``Exponent.pair_family,
      ``Exponent.gap_ge,
      ``Exponent.gap_le,
      ``Exponent.gap_le_rpow,
      ``Exponent.exponent_one,
      ``Exponent.theta_of_goodRadix,
      ``Exponent.theta_rational,
      ``Exponent.theta_ae] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
