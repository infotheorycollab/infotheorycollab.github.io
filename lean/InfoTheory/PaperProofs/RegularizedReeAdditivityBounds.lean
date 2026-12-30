import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReflectionLemma
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivacyMult
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.QuditBell
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyBasics
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerDomination
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyConvexity
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyDPI
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeProperties
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeRegularized
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Peeling
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.GqslDistillableKey
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingExamples
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingCommuting
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerThreshold
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivateStateAdditivity
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.GammaSwap
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReflectionTheorem
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.SelfConjugateClasses

/-!
# Lean 4 Formalization for `regularized-ree-additivity-bounds`

Entry module wiring all 19 support modules and certifying via `Lean.collectAxioms`
that every main theorem, proposition, lemma, and corollary depends exclusively on
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 1 (`lem:reflection`)**: `reflection_inequality`
- **Theorem 1 (`thm:reflection`)**: `reflection_strong_superadditivity`,
  `reflection_cross_additivity_iff`, `reflection_LU_self_conj_ssa`,
  `conjPairRate_basis_indep`, `conjPairRate_eq_of_LU_conj`
- **Corollary 1 (`cor:self-conj`)**: `self_conjugate_ssa`,
  `wernerState_isRealLUEligible`, `orthInvState_isRealLUEligible`,
  `multiQubitBellDiag_isRealLUEligible`
- **Proposition 1 (`prop:qudit-bell`)**: `quditBell_eligible`,
  `quditBell_isLUEligible`, `quditBell_conj_eq_swap`,
  `quditBell_conjPairRate_iff`, `quditBell_no_local_unitary_conj`
- **Theorem 2 (`thm:peeling`)**: `peeling_single`, `peeling_reg`,
  `admissible_of_mem_coneSEP`, `commuting_optimizer_hSEP_le_one`,
  `peeling_commuting_optimizer`
- **Corollary 2 (`cor:peeling-examples`)**: `isotropic_peeling_ssa`,
  `twoQubitBell_peeling_ssa`
- **Theorem 3 (`thm:werner`)**: `wernerK_admissible`, `werner_peeling_bounds`,
  `werner_relEntEntang`, `werner_sharp_W1`, `wernerL_lt_relEntEntang_of_gt`,
  `werner_single_copy_threshold`, `werner_reg_additive_below_threshold`,
  `werner_weak_additivity`, `werner_weak_strong_separation`,
  `werner_d3_gap_cert`
- **Theorem 4 (`thm:privacy-mult`)**: `privacy_test_multiplicativity`,
  `privacy_test_multiplicativity_std`, `privacy_test_hSEP_std`
- **Corollary 3 (`cor:private-add`)**: `private_state_additivity`,
  `private_state_additivity_full_rank`
- **Theorem 5 (`thm:gamma-swap`)**: `gammaSwap_additivity`,
  `gammaSwap_outside_RT_classes`, `gammaSwap_absPT_trace`,
  `gammaSwap_ppt_renyi_bound`, `gammaSwap_strict_separation`,
  `gammaSwap_alpha2_separation`, `gammaSwap_explicit_decay`
- **Theorem 6 (`thm:kd-ssa`)**: `distillable_key_ssa_slot1`,
  `distillable_key_ssa` (explicitly parameterized by the published GQSL hypothesis)
-/

run_cmd do
  for result in [
      -- Lemma 1 (`lem:reflection`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.reflection_inequality,
      -- Theorem 1 (`thm:reflection`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.reflection_strong_superadditivity,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.reflection_cross_additivity_iff,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.reflection_LU_self_conj_ssa,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.conjPairRate_basis_indep,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.conjPairRate_eq_of_LU_conj,
      -- Corollary 1 (`cor:self-conj`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.self_conjugate_ssa,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.wernerState_isLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.orthInvState_isLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.multiQubitBellDiag_isLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.wernerState_isRealLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.orthInvState_isRealLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.multiQubitBellDiag_isRealLUEligible,
      -- Proposition 1 (`prop:qudit-bell`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.quditBell_eligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.quditBell_isLUEligible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.quditBell_conj_eq_swap,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.quditBell_conjPairRate_iff,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.quditBell_no_local_unitary_conj,
      -- Theorem 2 (`thm:peeling`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.peeling_single,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.peeling_reg,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.admissible_of_mem_coneSEP,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.commuting_optimizer_hSEP_le_one,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.peeling_commuting_optimizer,
      -- Corollary 2 (`cor:peeling-examples`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.isotropic_peeling_ssa,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.twoQubitBell_peeling_ssa,
      -- Theorem 3 (`thm:werner`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.wernerK_admissible,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_peeling_bounds,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_relEntEntang,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_sharp_W1,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.wernerL_lt_relEntEntang_of_gt,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_single_copy_threshold,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_reg_additive_below_threshold,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_weak_additivity,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_weak_strong_separation,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.werner_d3_gap_cert,
      -- Theorem 4 (`thm:privacy-mult`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.privacy_test_multiplicativity,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.privacy_test_multiplicativity_std,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.privacy_test_hSEP_std,
      -- Corollary 3 (`cor:private-add`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.private_state_additivity,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.private_state_additivity_full_rank,
      -- Theorem 5 (`thm:gamma-swap`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_additivity,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_outside_RT_classes,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_absPT_trace,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_ppt_renyi_bound,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_strict_separation,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_alpha2_separation,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.gammaSwap_explicit_decay,
      -- Theorem 6 (`thm:kd-ssa`)
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.distillable_key_ssa_slot1,
      ``InfoTheory.PaperProofs.RegularizedReeAdditivityBounds.distillable_key_ssa] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
