import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.BssConvexity
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteTheorems
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.OverlapKernel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteAsymptotics
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.OperationalModel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.CitedInputs
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Lemma4AndSimplex
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem2Achievability
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GeneralLemmas
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Proposition2Collapse
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem4Dms
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem1GaussianW2
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem3GaussianRKL
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem4Gaussian
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.UniformQuantization
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ZeroCommunication
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TiltedGaussian
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarDual
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianList
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianMoments
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.VectorTransport
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianOverlap
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.CellLift
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TestChannel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianGrid
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianDistortion
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianSynthesis
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.BalancedChannel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TwoBooks
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.FiniteRealization
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianRefinement
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.LayerBounds
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.W2Synthesis
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarLimit
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianShannon

/-!
# Rate–Distortion–Perception Coding with Imperfect Realism: The Value of Common and Private Randomness

Top-level entry module aggregating proofs for
`paper/rdp-limited-common-randomness` (38 support modules):

### Core Algebraic, Convexity, and Finite-Blocklength Support Modules (7 modules)
- `GaussianCore`: diagonal and isotropic Gaussian maximum-entropy theorems, Gaussian
  conditional-variance lower bound (`gauss_mmse_lower_bound`), and vector Gaussian reverse-KL
  converse algebra.
- `ScalarAlgebra`: vector Gaussian $W_2^2$ finite-$R_d$ algebraic/geometric core and feasibility
  floor, scalar Gaussian $W_2^2$ explicit formula and strict finite-$R_d$ penalty, and scalar
  Gaussian reverse-KL closed form, perpetual separation, and $R > 1/2$-bit shrinkage.
- `BssConvexity`: BSS joint strict convexity of $F(x, y) = h_2^{-1}(x) \star h_2^{-1}(y)$ on
  $[0, 1)^2$ and convexity on $[0, 1]^2$ (**Proposition 1(a)**).
- `DiscreteCore`: finite-alphabet relative-entropy single-letterization, finite-alphabet TV soft
  covering, finite-$N$ Jensen KL soft covering, and TV entropy continuity.
- `DiscreteTheorems`: BSS reverse-KL single-letter converse and non-atomic deterministic-decoder
  infeasibility.
- `OverlapKernel`: overlap-kernel conditional Markov/domination properties and TV-mixture
  achievability bound.
- `DiscreteAsymptotics`: Hoeffding concentration, finite-$n$ Jensen KL soft-covering bounds,
  BSS reverse-KL achievability, forward-KL collapse bound, and finite-$n$ DMS reverse-KL converse.

### Full Operational Coding Model and Main Theorems (31 modules)
- `OperationalModel`: $(n, R, R_c, R_d)$ finite-alphabet (`DmsCode`) and general measurable
  (`GeneralCode`) codes (shared seed, randomized encoder, private decoder seed, decoder),
  induced joint/output laws, block distortion $D_n$, perception metrics $P_n$ (normalized
  reverse/forward KL, unnormalized block TV, $W_2^2$), limsup achievability (`DmsAchievable`,
  `GeneralAchievable`), and operational $D^*$ (`dmsDStar`, `generalDStar`).
- `CitedInputs`: explicit hypothesis structures and special-case checks for genuinely
  cited published theorems only (Carathéodory, Shannon's RD theorem, Wagner 2022 perfect-realism
  code, KL chain rule, Cuff 2013 Thm. VII.1 soft covering, existence of optimal couplings,
  Talagrand's $T_2$ inequality, and Qu et al. 2025 Thm. 2 at $R_d = \infty$ only).
- `Lemma4AndSimplex`: **Lemma 4** asymptotic limits (`lem_kl_sc_part1_limit`,
  `lem_kl_sc_part2_limit`), probability-simplex compactness/continuity, and operational
  **Theorem 2** converse (`thm_dms_rkl_converse_full`).
- `Theorem2Achievability`: full operational **Theorem 2** (`thm_dms_rkl_full`),
  **Proposition 1(b)** KL part (`prop_bss_rkl_full`), and **Proposition 2(b)** unnormalized
  reverse-KL collapse (`prop_collapse_b_full`).
- `GeneralLemmas`: **Lemma 1** general alphabets (`lem_sl_kl_general`), **Lemma 2** countable $A$
  with joint law and proved variance decomposition (`gaussJointCountable_var_decomp`,
  `lem_gauss_mmse_countable`), and **Lemma 3** general alphabets (`lem_tv_sc_general`).
- `Proposition2Collapse`: **Proposition 2(a)** DMS and vector Gaussian operational forward-KL
  collapse (`prop_collapse_a_dms_full`, `prop_collapse_a_gauss_full`) and **Proposition 2(c)**
  deterministic-decoder infeasibility for non-atomic sources (`prop_collapse_c_full`,
  `prop_collapse_c_gauss`).
- `Theorem4Dms`: overlap-kernel property 4 (`overlap_kernel_rate_branch`), full operational
  **Theorem 4(i)** finite-alphabet DMS block-TV characterization (`thm_tv_dms_full`), and
  **Proposition 1(b)** TV part (`prop_bss_tv_full`).
- `Theorem1GaussianW2`: compactness/attainment (`w2OptVal_attained`), $L^2$ orthogonal
  projection algebra, conditional operational **Theorem 1** (`thm_gauss_w2_full`), and operational
  **Corollary 1** (`cor_scalar_w2_full`, `cor_scalar_w2_c_quantizer`).
- `Theorem3GaussianRKL`: complete distortion+perception converse algebra
  (`gauss_rkl_converse_full_algebra`), compactness/attainment (`gaussRklFormula_attained`),
  conditional operational **Theorem 3** (`thm_gauss_rkl_full`), and operational **Corollary 2**
  (`cor_scalar_rkl_full`, `cor_scalar_rkl_c_minimizer`).
- `Theorem4Gaussian`: conditional operational **Theorem 4(ii)** vector Gaussian block-TV
  characterization (`thm_tv_gauss_full`). For budgets at least one,
  `thm_tv_gauss_unconstrained` needs only the classical Shannon theorem.

Theorem 1 below the feasibility floor follows by deterministic requantization
(`gauss_w2_infeasible`) and Shannon at the sum rate.
- `UniformQuantization`: the full vector feasibility equivalence in Theorem 1
  (`gauss_w2_finite_iff`) by rounding the cell masses of ordinary Shannon
  quantizers. This needs classical rate-distortion inputs alone.

- `ZeroCommunication`: exact vector Gaussian W₂ and TV curves at zero
  communication rate. The W₂ result uses classical Shannon RD alone,
  and the TV result is unconditional.

- `TiltedGaussian`: the operational zero-message reverse KL curve via
  exponential tilting and the Gibbs variational inequality.

- `ScalarDual`: an unconditional scalar Gaussian W₂ converse at every
  finite blocklength and all finite rates (`ScalarDual.scalar_bridge`).

- `GaussianList`: Gaussian likelihood tests for finite decompositions,
  including a source bound which averages over common seeds.
- `GaussianMoments`: unconditional vector reverse KL converse
  (`GaussianList.reverseKL_bridge`) using labelwise completion of squares.
- `VectorTransport`: vector W₂ converse (`GaussianList.vector_w2_bridge`)
  assuming only the existence of an optimal coupling. The operational
  version uses strict slack to dispense with that assumption.
- `GaussianOverlap`: unconditional vector block TV converse
  (`GaussianList.tv_bridge`) using a dominated law on each branch.

- `CellLift`: transfer from DMS codes via a measurable finite partition
  with exact cell distortion and bounded reverse KL or TV.

- `TestChannel`: Gaussian test channels with exact marginal laws, KL,
  regression, and finite Markov gluing after quantization.

- `GaussianGrid`: finite positive-mass partitions with vanishing squared error,
  Gaussian covariance clipping and bounded density ratios.

- `GaussianDistortion`: control of conditional means, reconstruction
  costs and the limit of the distortion bound for Gaussian test channels.

- `GaussianSynthesis`: operational diagonal Gaussian reverse KL and
  TV achievability from quantized auxiliaries and conditional resampling.

- `BalancedChannel`: exact marginal correction by maximal coupling,
  and finite blocklength synthesis from coarse and independent private lists.

- `TwoBooks`: simultaneous soft covering and two cost bounds for a
  common book and an independent refinement book, including zero-rate layers.

- `FiniteRealization`: finite-private-seed operational codes from balanced
  lists, with explicit coupling to the same decoder law.

- `GaussianRefinement`: the independent innovation representation of
  the target, information budgets and squared approximation bounds.

- `LayerBounds`: quantized two-layer distortion and transport bounds for
  each Gaussian coordinate with strict slack on positive information rates.

- `W2Synthesis`: Gaussian synthesis for all finite decoder rates and all
  feasible allocations, via an operational diagonal limit.

- `ScalarLimit`: Corollary 2 at infinite common seed rate, with the
  optimized limit, variance floor and unit-variance clipping.

- `GaussianShannon`: Shannon RD converse and deterministic quantization
  for diagonal Gaussian sources. All Gaussian coding inputs are discharged.

The three vector Gaussian formulas for positive diagonal covariance
are proved without external premises in `BalancedChannel.gaussian_w2`,
`TestChannel.gaussian_rkl`, and `GaussianList.gaussian_tv`.
`BalancedChannel.scalar_w2` includes the strict finite-seed penalty.
`TestChannel.wagner` proves the exact-rate perfect-realism input for
arbitrary finite alphabets. The finite DMS coding results still use the
connected support theorem and, for TV and forward KL, classical Shannon RD.
The general KL lemma has a countable version (`lem_sl_kl_countable`) using
conditional divergence with extended values. The transport inequality in
Corollary 1(c) uses the actual joint law (`generalPerW2_le_distortion`).
-/

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.RdpLimitedCommonRandomness
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "RdpLimitedCommonRandomness axiom guard found no theorems."
  logInfo m!"RdpLimitedCommonRandomness axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
