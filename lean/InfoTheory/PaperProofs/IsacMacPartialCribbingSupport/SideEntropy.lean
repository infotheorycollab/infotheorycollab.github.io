import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Record
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Decode

theorem independent_map (p : ProbDist X) (q : ProbDist Y) (f : X → A) (g : Y → B) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨a,b⟩
  simp only [ProbDist.map,ProbDist.prod,Prod.map,Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx,hy]

def hidden (p : ProbDist X) (f : X → A) := shannonEntropy p - shannonEntropy (p.map f)

theorem hidden_prod (p : ProbDist X) (q : ProbDist Y) (f : X → A) (g : Y → B) :
    hidden (p.prod q) (Prod.map f g) = hidden p f + hidden q g := by
  rw [hidden,independent_map,Bridge.shannonEntropy_prod,Bridge.shannonEntropy_prod,hidden,hidden]
  ring

theorem state_hidden (p : ProbDist (X × Y)) :
    hidden p Prod.fst = condEntropy (p.map Prod.swap) := by
  rw [hidden,condEntropy,Bridge.shannonEntropy_swap,Bridge.snd_map_swap,Known.Operational.map_fst_eq_fst]

theorem all_seen (p : ProbDist X) : hidden p id = 0 := by
  rw [hidden,Known.Operational.shannonEntropy_map_of_injective id Function.injective_id,sub_self]
end Decode
open Lean in
run_cmd do
  for n in #[``Decode.independent_map, ``Decode.hidden, ``Decode.hidden_prod, ``Decode.state_hidden, ``Decode.all_seen] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
