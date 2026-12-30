import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Defs
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CitedInputs
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Modulus
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.OperationalStructure
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Secrecy
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.EnvelopeContinuity
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartA
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartB
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartC
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCorner
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerTheorem
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.AsymReduction
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Tightness
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.TightnessPartC
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.TightnessWsd
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.AsymSeparation
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Impossibility
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.ImpossibilityOuterBound
import Lean

/-!
# Broadcast Channel Corner Duality: Formal Verification Entry Point

Machine-checked Lean 4 formalization of the analytical theorems, lemmas, and corollaries in
*Unified Corner-Point Duality for Two-Receiver Discrete Memoryless Broadcast Channels*:

- **Cited input witness (`CitedInputs.lean`):**
  `nairElGamal07_nonvacuous`, `corner_ordering` (Marton 1979 achievability is proved in
  `InfoTheory.Bridge.MartonCoding`; Nair–El Gamal 2007 UV outer bound is packaged as
  `NairElGamal07` with a proved non-vacuity witness).
- **Lemma 1 (`lem:modulus`, `Modulus.lean`):**
  `modulus_properties`, `modulus_condEntropy_le`.
- **Theorem 1 (`thm:structure`, `OperationalStructure.lean`, `Secrecy.lean`):**
  `corner_structure_abd`, `corner_structure_c`, `corner_structure`.
- **Corollary 1 (`cor:secrecy`, `Secrecy.lean`):**
  `bcCapacityRegionRandCeil_eq_bcCapacityRegion`, `corner_automatic_secrecy`.
- **Theorem 2 (`thm:duality`, `CornerDualityPartA/B/C.lean`, `MartonCorner.lean`, `MartonCornerTheorem.lean`):**
  `psiCurve_zero`, `psiCurve_one`, `corner_duality_part_a`, `corner_duality_part_b`,
  `mTilde_eq_mStar_and_card`, `corner_duality_part_c`.
- **Theorem 3 (`thm:tightness`, `Tightness.lean`, `TightnessWsd.lean`):**
  `corner_tightness_a`, `corner_tightness_b`, `double_markovity_obstruction`,
  `corner_tightness_c`, `corner_tightness_d`.
- **Lemma 2 (`lem:reduction`, `AsymReduction.lean`):**
  `asym_edge_convexity`, `strictConvexOn_asymM`, `asym_1d_convex_reduction`.
- **Theorem 4 (`thm:separation`, `AsymSeparation.lean`):**
  `gibbs_binaryEntropy_le`, `asym_separation_analytic_bridge` (analytic bridge paired with the
  160-bit exact-integer interval-arithmetic certificate in
  `paper/broadcast-channel-corner-duality/code/verify_corner_duality.py`).
- **Theorem 5 (`thm:impossibility`, `Impossibility.lean`, `ImpossibilityOuterBound.lean`):**
  `k_degraded_outer_bound`, `k_degraded_impossibility`.
-/

-- Standard-axiom guard: verify every public paper theorem/lemma/corollary depends ONLY on
-- standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
run_cmd do
  for result in #[
      -- Cited input witness & basic ordering
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.nairElGamal07_nonvacuous,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_ordering,
      -- Lemma 1 (lem:modulus)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.modulus_condEntropy_le,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.modulus_properties,
      -- Theorem 1 (thm:structure) & Corollary 1 (cor:secrecy)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_structure_abd,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_structure_c,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_structure,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.bcCapacityRegionRandCeil_eq_bcCapacityRegion,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_automatic_secrecy,
      -- Theorem 2 (thm:duality)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.psiCurve_zero,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.psiCurve_one,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_duality_part_a,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_duality_part_b,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.mTilde_eq_mStar_and_card,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_duality_part_c,
      -- Theorem 3 (thm:tightness)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_tightness_a,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_tightness_b,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.double_markovity_obstruction,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_tightness_c,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.corner_tightness_d,
      -- Lemma 2 (lem:reduction)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.asym_edge_convexity,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.strictConvexOn_asymM,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.asym_1d_convex_reduction,
      -- Theorem 4 (thm:separation, analytic bridge)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.gibbs_binaryEntropy_le,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.asym_separation_analytic_bridge,
      -- Theorem 5 (thm:impossibility)
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.k_degraded_impossibility,
      ``InfoTheory.PaperProofs.BroadcastChannelCornerDuality.k_degraded_outer_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
