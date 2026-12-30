import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Checkpoint
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Nonlinear
import Lean.Util.CollectAxioms

/-!
# An adder-relativization barrier for zero-error network coding

The unbalanced uniquely decodable code pair bound of Austrin, Kaski, Koivisto
and Nederlof is the explicit proposition `AKKN`. The nonlinear reduction takes
the base network and its two capacity properties as arguments. The hub and
coupled networks use local edge functions grouped by the old and new vertices.
No declaration resolves the general directed-network capacity question.
-/

open InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Lean in
run_cmd do
  for n in #[
      ``exact_model, ``vanishing_model,
      ``star_free, ``star_vanishing, ``InfoTheory.PaperProofs.NetworkCodingAdderRelativization.star_zero, ``root_bracket,
      ``parallel_bound, ``black_box,
      ``eight_routing, ``eight_vanishing, ``eight_positive, ``eight_removed,
      ``unequal_product, ``symmetric_product, ``exponent_characterization,
      ``reliability, ``lower_of_liminf, ``decay_of_error, ``star_exponent, ``strict_ceiling,
      ``sequential_full, ``Sequential.initial, ``Sequential.maps,
      ``source_chain, ``source_tournament, ``ChainBounds.equality, ``ChainBounds.all_equal,
      ``two_sites, ``LocalRecovery.product, ``hub_restrict, ``freeze_first, ``nonlinear_separation,
      ``pair_dichotomy, ``coset_index, ``quotient_decode, ``index_half, ``group_quasi,
      ``quasi_exact, ``capacity_dichotomy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
