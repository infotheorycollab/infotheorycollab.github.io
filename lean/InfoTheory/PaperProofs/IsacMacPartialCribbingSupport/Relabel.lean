import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Dialogue
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

def relabel (h : L → D) : {s : List Bool} → Dialogue X Y L s → Dialogue X Y D s
  | _,.endAt l => .endAt (h l)
  | _,.left f k => .left f (fun j => relabel h (k j))
  | _,.right g k => .right g (fun j => relabel h (k j))

theorem label_relabel (h : L → D) (c : Dialogue X Y L u) (x : X) (y : Y) :
    label (relabel h c) x y = h (label c x y) := by
  induction c <;> simp_all only [label,relabel]

theorem charge_relabel (h : L → D) (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (b : Bool) : charge b (relabel h c) p q = charge b c p q := by
  induction c generalizing p q <;> simp_all only [charge,relabel]

end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.relabel, ``Dialogue.label_relabel, ``Dialogue.charge_relabel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
