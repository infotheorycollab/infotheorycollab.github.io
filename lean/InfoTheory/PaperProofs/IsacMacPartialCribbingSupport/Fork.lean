import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rectangle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

variable {j k : ℕ}
def fork (p : ProbDist X) (q : ProbDist Y) (f : X → Fin j) (g : Y → Fin k)
    (F : Fin j → Fin k → ℝ) :=
  ∑ a, (p.map f).pmf a * ∑ b, (q.map g).pmf b * F a b

theorem fork_mean (p : ProbDist X) (q : ProbDist Y) (f : X → Fin j) (g : Y → Fin k)
    (F : Fin j → Fin k → X → Y → ℝ) :
    fork p q f g (fun a b => average (Observe.posterior p f a)
      (Observe.posterior q g b) (F a b)) =
    average p q (fun x y => F (f x) (g y) x y) := by
  let c : Dialogue X Y (Fin j × Fin k) [false,true] :=
    .left f fun a => .right g fun b => .endAt (a,b)
  simpa only [c,label,expect,fork] using rectangle c p q (fun v => F v.1 v.2)

theorem average_add (p : ProbDist X) (q : ProbDist Y) (f g : X → Y → ℝ) :
    average p q (fun x y => f x y + g x y) = average p q f + average p q g := by
  simp only [average,mul_add,sum_add_distrib]

theorem average_const (p : ProbDist X) (q : ProbDist Y) (t : ℝ) :
    average p q (fun _ _ => t) = t := by
  simp only [average,← sum_mul,ProbDist.sum_one,one_mul]
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.fork, ``Dialogue.fork_mean, ``Dialogue.average_add, ``Dialogue.average_const] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
