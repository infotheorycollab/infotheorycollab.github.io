import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Vamos
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RationalWeights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Gadget
namespace Vamos
def circuit (s : Finset (Fin 8)) : Bool :=
  decide (s ∈ ({ {0,1,2,3}, {0,1,4,5}, {0,1,6,7}, {2,3,4,5}, {2,3,6,7} } :
    Finset (Finset (Fin 8))))

def rank (s : Finset (Fin 8)) : ℕ := if circuit s then 3 else min 4 s.card
def q (s : Finset (Fin 8)) : ℚ := rank s
def g := realRank q + modular 8

lemma shifted (s : Finset (Fin 8)) : g s = ((rank s + s.card : ℕ) : ℝ) := by
  simp [g,realRank,q,modular]

lemma top : g univ = 12 := by
  rw [shifted,show rank univ + (univ : Finset (Fin 8)).card = 12 by decide]
  norm_num

lemma zy_value : zy (compressed g) = -1 := by
  let w := fun s : Finset (Fin 4) => rank (s.biUnion pairs) + (s.biUnion pairs).card
  have he (s) : compressed g s = (w s:ℝ) := shifted _
  unfold zy
  simp only [he]
  rw [show w {0} = 4 by decide]
  rw [show w {0,1} = 8 by decide]
  rw [show w {2} = 4 by decide]
  rw [show w {3} = 4 by decide]
  rw [show w {2,3} = 7 by decide]
  rw [show w {2,0} = 7 by decide]
  rw [show w {3,0} = 7 by decide]
  rw [show w {2,1} = 7 by decide]
  rw [show w {3,1} = 7 by decide]
  rw [show w {2,3,0} = 10 by decide]
  rw [show w {2,3,1} = 10 by decide]
  norm_num

theorem lower : 1/22 ≤ coneDist g := separation _ zy_value

lemma numerical_bounds :
    (1.082:ℝ)/10000 < 1/9240 ∧ (1.647:ℝ)/10000000 < 1/6070372 ∧
    (1:ℝ)/9240 = (1/22)/(5*(8-1)*12) ∧
    (1:ℝ)/6070372 = (1/22)/(2*(8-1)*(12+19697)) := by
  norm_num

end Vamos

open Lean in
run_cmd do
  for n in #[``Vamos.top, ``Vamos.zy_value, ``Vamos.lower, ``Vamos.numerical_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
