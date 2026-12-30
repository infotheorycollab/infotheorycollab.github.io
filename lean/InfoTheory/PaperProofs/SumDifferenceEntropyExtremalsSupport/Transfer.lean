import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Embed
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Translate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {H : Type} [AddCommGroup H] {f : G →+ H} (hf : Function.Injective f)
include hf

theorem embed_entropy (P : GroupPMF G) : (P.map f).entropy = P.entropy :=
  entropy_map_of_injOn _ _ hf.injOn

theorem embed_plus (P : GroupPMF G) : plus (P.map f) = plus P := by
  unfold plus
  rw [embed_conv hf,embed_entropy hf,embed_entropy hf]

theorem embed_minus (P : GroupPMF G) : minus (P.map f) = minus P := by
  unfold minus
  rw [embed_reflect hf,embed_conv hf,embed_entropy hf,embed_entropy hf]

theorem embed_cmax : cmax G ≤ cmax H := by
  apply csSup_le (show (ratios G).Nonempty from ⟨1,Set.mem_insert _ _⟩)
  rintro r (rfl|⟨P,hp,hd,rfl⟩)
  · exact cmax_one
  refine le_csSup (show BddAbove (ratios H) from ⟨2,fun x h => ratio_bound x h⟩) ?_
  refine Or.inr ⟨P.map f,embed_finite hf hp,by rwa [embed_minus hf],?_⟩
  rw [rho,rho,embed_plus hf,embed_minus hf]

theorem embed_shift (P : GroupPMF G) (a : G) :
    ((shift a P).map f).entropy = P.entropy ∧
    plus ((shift a P).map f) = plus P ∧ minus ((shift a P).map f) = minus P := by
  rw [embed_entropy hf,embed_plus hf,embed_minus hf]
  unfold plus minus
  rw [reflect_shift,shift_conv,shift_conv,shift_entropy,shift_entropy,shift_entropy]
  exact ⟨rfl,rfl,rfl⟩

open Lean in
run_cmd do
  for n in #[``embed_entropy, ``embed_plus, ``embed_minus, ``embed_cmax, ``embed_shift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
