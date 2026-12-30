import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Flat
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def label (s : Bool) (p : G × G) := if s then p.1 + p.2 else p.1 - p.2
def increment (s : Bool) (P : GroupPMF G) := if s then plus P else minus P

theorem difference_law (P : GroupPMF G) :
    (P.prod P).map (label false) = P.conv (reflect P) := by
  apply GroupPMF.ext
  intro z
  unfold conv
  simp only [GroupPMF.map]
  rw [← (Equiv.prodCongr (Equiv.refl G) (Equiv.neg G)).tsum_eq
    (fun p : G × G => if p.1+p.2 = z then (P.prod (reflect P)).pmf p else 0)]
  apply tsum_congr
  intro p
  simp [prod,reflect,label,sub_eq_add_neg]

theorem increment_law (s : Bool) (P : GroupPMF G) :
    increment s P = ((P.prod P).map (label s)).entropy - P.entropy := by
  cases s
  · rw [difference_law]; rfl
  rfl

variable {A : Finset G} (ha : A.Nonempty)

theorem flat_pair : (flat A ha).prod (flat A ha) = flat (A ×ˢ A) (ha.product ha) := by
  apply GroupPMF.ext
  rintro ⟨x,y⟩
  by_cases h : x ∈ A <;> by_cases k : y ∈ A <;>
    simp [flat,prod,h,k,mul_comm]

theorem flat_increment (s : Bool) :
    increment s (flat A ha) =
      ((flat (A ×ˢ A) (ha.product ha)).map (label s)).entropy - log A.card := by
  rw [increment_law,flat_entropy,flat_pair]

open Lean in
run_cmd do
  for n in #[``label, ``increment, ``difference_law, ``increment_law, ``flat_pair, ``flat_increment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
