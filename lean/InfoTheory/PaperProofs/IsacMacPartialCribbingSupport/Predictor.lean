import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FiberLaw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WordBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G : Type} (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) (x : X)

namespace Decode
variable [Nonempty Y]

def forecast (t : G) : ProbDist Y :=
  if h : ∃ u, g u = t ∧ 0 < p.pmf u then
    fiberLaw p W g h.choose h.choose_spec.2
  else ProbDist.uniform

theorem at_tag (hx : 0 < p.pmf x) :
    forecast p W g (g x) = fiberLaw p W g x hx := by
  have h : ∃ u, g u = g x ∧ 0 < p.pmf u := ⟨x,rfl,hx⟩
  rw [forecast,dif_pos h]
  have e := h.choose_spec.1
  unfold fiberLaw
  congr 1
  funext y
  simp [jointMass,fiber,e]

theorem forecast_ac (hx : 0 < p.pmf x) :
    AbsCont (W x) (forecast p W g (g x)) := by
  rw [at_tag p W g x hx]
  exact dominates p W g x hx

theorem mean_price :
    ∑ u, p.pmf u * price (W u) (forecast p W g (g u)) = gain p W g := by
  unfold gain
  refine sum_congr rfl fun u _ => ?_
  rcases (p.nonneg u).eq_or_lt with hu|hu
  · rw [← hu,zero_mul,zero_mul]
  rw [at_tag p W g u hu]
  simp only [price,fiberLaw,div_div_eq_mul_div]

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.forecast, ``Decode.at_tag, ``Decode.forecast_ac, ``Decode.mean_price] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
