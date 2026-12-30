import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Blocks
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- The same nonnegative cross term controls the two signs. -/
theorem mixture_transfer {H : Type} [AddCommGroup H] [Fintype G]
    (t : Weight) (V : GroupPMF G) {T : GroupPMF H} (ht : T.HasFiniteEntropy) :
    0 ≤ cross V T ∧
    (∃ e ∈ Set.Icc (-binEnt t.val) (2*binEnt t.val),
      plus (block t V T) = t.val*(1-t.val)*cross V T +
        t.val^2*(plus V + plus T) + e) ∧
    (∃ e ∈ Set.Icc (-binEnt t.val) (2*binEnt t.val),
      minus (block t V T) = t.val*(1-t.val)*cross V T +
        t.val^2*(minus V + minus T) + e) := by
  refine ⟨cross_nonneg V T,block_entropy t V V ht ht rfl,?_⟩
  unfold minus
  rw [reflect_block]
  exact block_entropy t V (reflect V) ht (reflect_finite ht) (reflect_entropy T)

open Lean in
run_cmd do
  for n in #[``mixture_transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
