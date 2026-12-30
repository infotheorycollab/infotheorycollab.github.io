import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AuxSecrecy
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.PositionLabelConverse
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.RaoPrabhakaranExact
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.RaoPrabhakaranAsymp
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveTree
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.PolarRecursionAsymp
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveCore
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.LinearDeficitAnalytic
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveProtocol
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveSecrecy
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveMain

/-!
# Alternating-Reserve Achievability, Position-Label Converse, and Rao–Prabhakaran Bounds for BSC Oblivious Transfer

Guarded entry module for `paper/oblivious-transfer-capacity-bsc/main.tex`:

- **Lemma 1 (`lem:lhl`)**: `subdist_leftover_hash_lemma`
- **Lemma 2 (`lem:ent-cont`)**: `condEntropy_continuity_uniform`
- **Theorem 1 (`thm:achiev`)**: `alternating_reserve_achievability`,
  `alternating_reserve_posLabelCapacity_le`
- **Corollary 1 (`cor:linear-deficit`)**: `exists_cStar_attained`, `cor_linear_deficit_analytic`,
  `cor_linear_deficit`
- **Theorem 2 (`thm:sw-asymp`)**: `polar_deficit_identity`, `polar_deficit_lower_bound`,
  `polar_deficit_upper_bound`, `sw_sup_asymp`
- **Theorem 3 (`thm:label-barrier`)**: `PassiveOTProtocol.position_label_nonasymp_barrier`,
  `PassiveOTProtocol.position_label_weak_asymp_barrier`,
  `PassiveOTProtocol.position_label_asymp_barrier`, `half_binaryEntropy_two_mul_le`
- **Corollary 2 (`cor:lab-tight`)**: `cor_lab_tight`, `cor_lab_tight_liminf_limsup`
- **Proposition 1 (`prop:class-membership`)**:
  `PassiveOTProtocol.zero_position_label_of_disjoint_key_recovery`,
  `ARParams.toProtocol_isPositionLabel`
- **Theorem 4(a) (`thm:rp-exact`(a))**: `rpBound_eq_binaryEntropy_sub_delta`,
  `rpBound_collapse_threshold`
- **Theorem 4(b) (`thm:rp-exact`(b))**: `delta_lower_bound`, `delta_upper_bound_small`,
  `delta_div_sq_tendsto`
- **Theorem 4(c) analytic (`thm:rp-exact`(c))**: `half_binaryEntropy_lt_rpBound_small`
-/

open Lean InfoTheory.PaperProofs.ObliviousTransferCapacityBsc in
run_cmd do
  for result in [
      -- Lemma 1 (lem:lhl) & Lemma 2 (lem:ent-cont)
      ``subdist_leftover_hash_lemma,
      ``condEntropy_continuity_uniform,
      -- Theorem 1 (thm:achiev)
      ``alternating_reserve_achievability,
      ``alternating_reserve_posLabelCapacity_le,
      -- Corollary 1 (cor:linear-deficit)
      ``exists_cStar_attained,
      ``cor_linear_deficit_analytic,
      ``cor_linear_deficit,
      -- Theorem 2 (thm:sw-asymp)
      ``polar_deficit_identity,
      ``polar_deficit_lower_bound,
      ``polar_deficit_upper_bound,
      ``sw_sup_asymp,
      -- Theorem 3 (thm:label-barrier)
      ``PassiveOTProtocol.position_label_nonasymp_barrier,
      ``PassiveOTProtocol.position_label_weak_asymp_barrier,
      ``PassiveOTProtocol.position_label_asymp_barrier,
      ``half_binaryEntropy_two_mul_le,
      -- Corollary 2 (cor:lab-tight)
      ``cor_lab_tight,
      ``cor_lab_tight_liminf_limsup,
      -- Proposition 1 (prop:class-membership)
      ``PassiveOTProtocol.zero_position_label_of_disjoint_key_recovery,
      ``ARParams.toProtocol_isPositionLabel,
      -- Theorem 4(a), (b), (c) (thm:rp-exact)
      ``rpBound_eq_binaryEntropy_sub_delta,
      ``rpBound_collapse_threshold,
      ``delta_lower_bound,
      ``delta_upper_bound_small,
      ``delta_div_sq_tendsto,
      ``half_binaryEntropy_lt_rpBound_small] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
