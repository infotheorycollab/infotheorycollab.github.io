import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Defs
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ShiftStructure
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.SmoothMax
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ComponentTails
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergStep
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergReplace
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergReplace2
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianInterpTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianInterp
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ComparisonTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Comparison
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLawsTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLawsCore
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLaws
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.UnrestrictedOptimum

/-!
# Peak Ambiguity of Random Communication Signals Under a Power Cap

Guarded entry module for `paper/peak-ambiguity-random-signaling/main.tex`
(full §1.6 closure of all 4 stated analytical results + Appendix A, proved from scratch
with zero `CitedInputs`):

- **Lemma 1 (`lem:compare`):**
  `lemma1_compare`
- **Lemma 2 (`lem:structure`):**
  `lemma2_structure_indep_and_tail`, `sum_diagEnergy_joint_le`, `sum_diagEnergy_ranging_le`
- **Theorem 1 (`thm:main`):**
  `theorem1_main`, `theorem1_sublinear_cap`
- **Theorem 2 (`thm:free`):**
  `theorem2_free`, `exists_unitary_minimizer`, `idftMat_mem_unitaryGroup`,
  `modShiftMat_periodicRanging_idftMat`, `normPeakSq_idftMat_eq_zero_of_energyVar_zero`,
  `expect_gaussPeakSq_ge_v_mul_gauss1PeakSq`
- **Appendix A (Uniform Component Tails):**
  `appendixA_component_tail_le`
-/

open Lean InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling in
run_cmd do
  for result in [
      -- Lemma 1 (lem:compare)
      ``lemma1_compare,
      -- Lemma 2 (lem:structure)
      ``lemma2_structure_indep_and_tail,
      ``sum_diagEnergy_joint_le,
      ``sum_diagEnergy_ranging_le,
      -- Theorem 1 (thm:main)
      ``theorem1_main,
      ``theorem1_sublinear_cap,
      -- Theorem 2 (thm:free)
      ``theorem2_free,
      ``exists_unitary_minimizer,
      ``idftMat_mem_unitaryGroup,
      ``modShiftMat_periodicRanging_idftMat,
      ``normPeakSq_idftMat_eq_zero_of_energyVar_zero,
      ``expect_gaussPeakSq_ge_v_mul_gauss1PeakSq,
      -- Appendix A (Uniform Component Tails)
      ``appendixA_component_tail_le] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
