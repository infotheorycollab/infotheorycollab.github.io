import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ChainResult
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequenceMaps
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightPositive
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.StarResult
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.RandomBook
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Select
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightCode
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.StarExponent
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Miss
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.BinBudget
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.BlackBox
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.CapacityDichotomy
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.CosetDecoder
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FrameBound
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FrozenLoss
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Reliability
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.StarCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

/-! Joint import of compiled support modules.
The adder converses take AKKN as an explicit hypothesis. -/

open Lean in
run_cmd do
  for n in #[``source_chain, ``source_tournament, ``ChainBounds.equality, ``ChainBounds.all_equal,
      ``sequential_full, ``Sequential.maps, ``Sequential.initial, ``eight_positive, ``eight_removed, ``eight_routing, ``eight_vanishing, ``star_free, ``star_zero, ``star_vanishing, ``random_book, ``mean_tail, ``mean_AB, ``implements_eight, ``select_rows, ``prune_rows, ``multi_fit, ``miss_step, ``avg_two, ``implements_six, ``star_exponent, ``black_box, ``exact_model, ``vanishing_model, ``capacity_dichotomy, ``exponent_characterization, ``reliability, ``Frame.zero_bound, ``Frame.strong_converse, ``unequal_product, ``symmetric_product, ``bin_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
