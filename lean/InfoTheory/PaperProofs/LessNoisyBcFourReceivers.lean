import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Instance
import Lean.Util.CollectAxioms

/-!
# Superposition coding for four less-noisy receivers beyond interleavability

Entry module for the paper on this subject. It checks the axioms of the numbered results, which are
stated in the supporting modules in terms of the objects of the frozen problem file: block codes, the closed capacity region, the
closed superposition region, and the less-noisy order.
-/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z Y₁ Y₂ Y₃ Y₄ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁] [Fintype Y₂]
  [Fintype Y₃] [Fintype Y₄]

open Lean in
run_cmd do
  for n in #[``hist_mono, ``dom_prof, ``dom_degraded, ``support_le, ``support_excess,
      ``capacity_subset, ``capacity_eq, ``converse_of_degraded, ``converse_of_proportional,
      ``converse_bec_bsc, ``env_reserve, ``converse_erasure, ``sdpi_bsc, ``converse_ebsc,
      ``interleavable_bound, ``certificate, ``chain_B, ``chain_E_open, ``chain_E,
      ``superposition_solo, ``supCoding_eq, ``dom_of_ge, ``converse_any_top, ``chain_any, ``sdpi_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
