import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.Basic
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.EntropyBounds
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.PairedFanoSqueeze
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.WalshMartingale
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.LatticeRigidity
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.Achievability
import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.SingleLetterBarrier

/-!
# Weak-Correlation Asymptotics and Structural Rigidity for Correlated Sources over the Binary Adder MAC

Kernel-verified Lean 4 entry module re-exporting and guarding every analytical theorem,
proposition, and lemma of the manuscript:

- **Theorem 1 (`thm:main`)**: `main_asymptotics`
- **Theorem 2 (`thm:rigidity`)**: `structural_rigidity`
- **Theorem 3 (`thm:barrier`)**: `single_letter_barrier`
- **Proposition 1 (`prop:prior`)**: `prior_bounds_asymp`
- **Lemma 1 (`lem:quad-entropy`)**: `quad_entropy_bounds`
- **Lemma 2 (`lem:squeeze`)**: `paired_fano_squeeze`
- **Lemma 3 (`lem:walsh`)**: `walsh_corr_bound`
- **Lemma 4 (`lem:martingale`)**: `martingale_orthonormal`
- **Lemma 5 (`lem:coupling`)**: `sequential_coupling`
- **Lemma 6 (`lem:lattice`)**: `trig_lattice_rigidity`
- **Lemma 7 (`lem:wyner-max`)**: `wyner_aux_max`

Zero `CitedInputs`, zero `sorry`, zero `admit`, zero custom axioms.
-/

open Lean InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac in
run_cmd do
  for result in [
      ``main_asymptotics,
      ``structural_rigidity,
      ``single_letter_barrier,
      ``prior_bounds_asymp,
      ``quad_entropy_bounds,
      ``paired_fano_squeeze,
      ``walsh_corr_bound,
      ``martingale_orthonormal,
      ``sequential_coupling,
      ``trig_lattice_rigidity,
      ``wyner_aux_max,
      ``optimalTransmissionRatio_ge_x0,
      ``optimalTransmissionRatio_le_upper,
      ``optimalTransmissionRatio_zero_le,
      ``rhoSLm_ge_barrier,
      ``rhoSL_le_upper,
      ``rhoLSW_ge_barrier,
      ``rhoKU_eq_exact] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
