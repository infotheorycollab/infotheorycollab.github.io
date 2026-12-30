import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.AllSizes
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.BinaryStrict
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.OptimumRatio
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ValidSpectrum
import Lean.Util.CollectAxioms

/-!
# Sum–difference entropy extremals

The finite interval checks in the supplement furnish the strict numerical
hypotheses of `sumset_record`, `endpoint_embedding` and `sharp_envelope`.
The signs false and true correspond to difference and sum respectively.
-/
open InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Lean in
run_cmd do
  for n in #[``tail_decomposition, ``affine_slice, ``finite_infimum, ``integer_rates,
      ``typical_optimum, ``full_optimum, ``sumset_record, ``Achieves.all_sizes,
      ``difference_count, ``mixture_transfer, ``strict_upper, ``strict_endpoint,
      ``endpoint_embedding, ``lattice_cmax, ``sharp_envelope, ``all_orders,
      ``defined_lower, ``quarter_valid, ``positive_sup, ``quarter_inf, ``near_nontrivial, ``eventually_tiny, ``explicit_expansions,
      ``three_improves, ``optimum_improves, ``infimum_expansion, ``binary_suboptimal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
