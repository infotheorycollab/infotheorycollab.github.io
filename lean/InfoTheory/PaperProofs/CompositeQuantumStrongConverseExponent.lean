import Lean
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.BasicSnCore
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.MatrixFoundations
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.BasicSn
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.TraceInequalities
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.ArakiLiebThirring
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.PolarDuality
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem1Polar
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem1Parts234
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.SingletonTheorems
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem3SingletonPolar
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2Holder
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2Part2
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2UnivTest
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem4Covering
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem5Gibbs
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem6Entanglement
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem6Part2Full
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem7Counterexamples
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem7Part3Full

/-!
# Composite Quantum Strong Converse Exponents — Entry Module

This module imports all 19 support modules formalizing every numbered result in the paper
*Composite Quantum Strong Converse Exponents via Polar Duality and Sequential Löwner Chaining*
(Lemmas 1–2 and Theorems 1–7), and verifies via a compile-time `run_cmd` axiom guard that
every exported theorem depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Result Index
- **Lemma 1 (`lem:basic-sn`):** `lemma1_basic_sn`
- **Theorem 1 (`thm:polar`):**
  - Part 1: `theorem1_part1_polar_saddle` (with `bft_variational`, `measuredRenyiExp_le_sandwichedRenyiExp`, `appendixA_pinching_bound`)
  - Part 2: `theorem1_part2_sand_meas_lip`
  - Part 3: `theorem1_part3_conjugate_and_gaps`, `theorem1_part3_two_stage_gaps`
  - Part 4: `theorem1_part4_singleton_collapse`, `theorem1_part4_singleton_limit`
- **Theorem 2 (`thm:smooth`):** `theorem2_part1_smooth_point`, `theorem2_part2_corner_localization`
- **Theorem 3 (`thm:singleton-polar`):** `theorem3_singleton_polar`
- **Lemma 2 (`lem:holder-univ`):** `lemma2_part1_holder_curve`, `lemma2_part2_univ_test`
- **Theorem 4 (`thm:covering`):**
  - Part 1: `theorem4_part1_covering_bound`, `theorem4_part1_limit`
  - Part 2: `theorem4_part2_of_deltaCov_zero`, `theorem4_part2_i_deltaSep_zero`,
    `theorem4_part2_subexp_cover`, `theorem4_part2_iv_compound_faithful`
- **Theorem 5 (`thm:gibbs`):**
  - Part 1: `deltaSep_zero_of_per_cut_bound` (with `markovMat_cut_bound`)
  - Part 2: `theorem5_part2_commuting_gibbs_cut`
  - Part 3(i): `theorem5_part3_i_loewner_expansional_equiv`, `theorem5_part3_i_weyl_Z_bound`,
    `theorem5_part3_i_multicut_chaining`
  - Part 3(ii): `theorem5_part3_ii_bch_bound`
  - Part 3(iii): `theorem5_part3_iii_araki_extension` (conditional on cited Araki 1969 uniform bound)
- **Theorem 6 (`thm:entanglement`):**
  - Part 1(i): `pptr_primal_tensor_stable`, `pptr_posPolar_eq`, `pptr_polar_tensor_stable`
  - Part 1(ii): `theorem6_part1_ii_ppt_polar_failure_ge3`, `theorem6_part1_ii_ppt_polar_failure_all`
  - Part 2(i): `pure_frechet_lower_bound`, `theorem6_part2_i_pure_states`
  - Part 2(ii): `theorem6_part2_ii_isotropic_polar_witness`, `theorem6_part2_ii_isotropic_states`
  - Part 2(iii): `theorem6_part2_iii_audenaert_companion`, `theorem6_part2_iii_werner_states`
- **Theorem 7 (`thm:counterexamples`):**
  - Part 1: `theorem7_part1_polar_witness_all_m`, `theorem7_concave_two_witness_bound`
    (directed-rounding interval bounds in Eq. `eq:bp-gap` certified by `code/verify_paper.py`)
  - Part 2: `theorem7_part2_witnessA_symbolic`, `theorem7_part2_witnessC_symbolic`,
    `theorem7_concave_two_witness_bound`
    (directed-rounding interval bounds in Eq. `eq:nonpolar-gap` certified by `code/verify_paper.py`)
  - Part 3: `theorem7_part3_rel_polar_failure_n2`, `theorem7_part3_renyi_min_at_unif`,
    `theorem7_part3_exact_identity`, `theorem7_part3_gap1_strict`,
    `theorem7_part3_gap2_strict`, `theorem7_part3_support_rigidity`
-/

open Lean
open InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

run_cmd do
  for result in #[
      -- Matrix & analytical foundations
      ``sion_minimax_ereal,
      ``loewner_heinz,
      ``hansen_pedersen_rpow,
      ``matRpow_operator_concave,
      ``araki_lieb_thirring,
      ``bft_variational,
      ``measuredRenyiExp_le_sandwichedRenyiExp,
      -- Lemma 1 (lem:basic-sn)
      ``BlockHypothesis.lemma1_basic_sn,
      -- Theorem 1 (thm:polar)
      ``theorem1_part1_polar_saddle,
      ``theorem1_part2_sand_meas_lip,
      ``theorem1_part3_conjugate_and_gaps,
      ``theorem1_part3_two_stage_gaps,
      ``theorem1_part4_singleton_collapse,
      ``theorem1_part4_singleton_limit,
      -- Theorem 2 (thm:smooth)
      ``theorem2_part1_smooth_point,
      ``theorem2_part2_corner_localization,
      -- Theorem 3 (thm:singleton-polar)
      ``theorem3_singleton_polar,
      -- Lemma 2 (lem:holder-univ)
      ``lemma2_part1_holder_curve,
      ``lemma2_part2_univ_test,
      -- Theorem 4 (thm:covering)
      ``theorem4_part1_covering_bound,
      ``theorem4_part1_limit,
      ``theorem4_part2_of_deltaCov_zero,
      ``theorem4_part2_i_deltaSep_zero,
      ``theorem4_part2_subexp_cover,
      ``theorem4_part2_iv_compound_faithful,
      -- Theorem 5 (thm:gibbs)
      ``deltaSep_zero_of_per_cut_bound,
      ``theorem5_part1_markov_end_to_end,
      ``theorem5_part2_commuting_gibbs_cut,
      ``theorem5_part2_commuting_gibbs_end_to_end,
      ``theorem5_part3_i_loewner_expansional_equiv,
      ``theorem5_part3_i_weyl_Z_bound,
      ``theorem5_part3_i_multicut_chaining,
      ``localHamiltonian1D_adPow_bound,
      ``theorem5_part3_ii_bch_bound,
      ``theorem5_part3_high_temp_gibbs_end_to_end,
      ``theorem5_part3_iii_araki_extension,
      -- Theorem 6 (thm:entanglement)
      ``pptr_primal_tensor_stable,
      ``pptr_posPolar_eq,
      ``pptr_polar_tensor_stable,
      ``theorem6_part1_ii_ppt_polar_failure_ge3,
      ``theorem6_part1_ii_ppt_polar_failure_all,
      ``pure_frechet_lower_bound,
      ``theorem6_part2_i_pure_states,
      ``theorem6_part2_i_pure_states_closed,
      ``theorem6_part2_ii_isotropic_polar_witness,
      ``theorem6_part2_ii_isotropic_states,
      ``theorem6_part2_ii_isotropic_states_closed,
      ``theorem6_part2_iii_audenaert_companion,
      ``theorem6_part2_iii_werner_states,
      ``theorem6_part2_iii_werner_states_closed,
      -- Theorem 7 (thm:counterexamples)
      ``theorem7_part1_polar_witness_all_m,
      ``theorem7_part2_witnessA_symbolic,
      ``theorem7_part2_witnessC_symbolic,
      ``theorem7_concave_two_witness_bound,
      ``DisjointNull_polar_tensor_stable,
      ``theorem7_part3_rel_polar_failure_n2,
      ``theorem7_part3_renyi_min_at_unif,
      ``theorem7_part3_exact_identity,
      ``theorem7_part3_fenchel_biconj,
      ``theorem7_part3_gap1_strict,
      ``theorem7_part3_gap2_strict,
      ``theorem7_part3_support_rigidity,
      ``theorem7_part3_deltaSep_bounds,
      ``theorem7_part3_operational_limit] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
