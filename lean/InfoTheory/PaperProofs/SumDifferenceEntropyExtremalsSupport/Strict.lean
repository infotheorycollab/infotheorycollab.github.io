import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Center
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Criterion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- Strict concentrated-atom upper estimate under the exponential criterion. -/
theorem strict_upper (q : Weight) (hq : 0 < q.val) (hhalf : q.val < 1/2)
    {P : GroupPMF G} (hp : AtMass q P) (hc : criterion q (K G)) :
    rho P < 1/(1-q.val*K G) := by
  obtain ⟨hf,⟨a,ha⟩,_⟩ := hp
  have hz : (shift a P).pmf 0 = 1-q.val := by simp [shift,ha]
  obtain ⟨R,hr,hz',he⟩ := center q hq (shift_finite a hf) hz
  rw [← shift_ratio a,he]
  exact strict_spike q hq hhalf hr hz' hc

open Lean in
run_cmd do
  for n in #[``strict_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
