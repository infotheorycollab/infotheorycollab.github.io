import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EchoView
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CausalPair
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.StrategyTables
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ResetLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

/-!
Additional verification for the strategy hierarchy and the exact
message counts in the Appendix. The original entry covers separation,
the tangent estimate, the XOR–AND capacity and the outer slice.
The conditional-law instantiation and superchannel coding input are
documented separately from the finite rate-test deductions.
-/
open Lean in
run_cmd do
  for n in #[``Xor.echo_origin, ``Xor.echo_single, ``Xor.single_fano, ``Xor.single_max, ``Xor.Duplex.transcript, ``Xor.CausalPair.valid, ``Packing.strategy_tables, ``Dialogue.combine_charge, ``Xor.Frame.gain₁_eq, ``Xor.Frame.gain₂_eq, ``Xor.test_inclusion, ``Xor.test_gap, ``Thinning.submatrix, ``Strategy.MatrixCode.realize_subset, ``Strategy.padded_operational, ``Strategy.sharing, ``Strategy.reset_concat, ``Strategy.reset_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
