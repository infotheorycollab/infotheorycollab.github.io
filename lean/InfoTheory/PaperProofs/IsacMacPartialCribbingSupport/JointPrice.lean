import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MixCost
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.JointLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

variable [NeZero n] [Nonempty M] [Nonempty N]

variable {O : Type} [Fintype O] [Nonempty O] (C : Channel A B X Y G H O D E)
open Decode

def unconditional (v : (Fin n → A) × (Fin n → B)) (i : Fin n) :=
  forecast (P.induced z C.a C.b).law (C.W (v.1 i) (v.2 i)) (fun _ => ()) ()

theorem joint_cost (hc : P.causal) :
    average (inputs M n C.a) (inputs N n C.b) (fun x y =>
      ∑ i, price (P.transition z C (x,y) i) (P.unconditional z C (x.1,y.1) i)) / n =
      C.joint (P.induced z C.a C.b) := by
  let U := P.induced z C.a C.b
  let F := fun (v : X × Y) (u : A) (w : B) =>
    price (C.W u w v) (forecast U.law (C.W u w) (fun _ => ()) ())
  refine (P.sample_mean z C.a C.b hc (fun _ _ => F)).trans
    ((U.mean_mix C.a C.b F).trans ?_)
  unfold Channel.joint stateGain average
  exact sum_congr rfl fun i _ => congrArg (C.a.pmf i * ·) (sum_congr rfl fun k _ =>
    congrArg (C.b.pmf k * ·) (mean_price U.law (C.W i k) (fun _ => ())))

theorem joint_ac (x : Record M A n) (y : Record N B n) (hx : 0 < (inputs M n C.a).pmf x)
    (hy : 0 < (inputs N n C.b).pmf y) (i : Fin n) :
    AbsCont (P.transition z C (x,y) i) (P.unconditional z C (x.1,y.1) i) :=
  forecast_ac (P.induced z C.a C.b).law (C.W (x.1 i) (y.1 i)) (fun _ => ())
    (P.send z C.a C.b x y i)
    (P.positive_input (inputs M n C.a) (inputs N n C.b) [] z x y hx hy i)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.unconditional, ``Policy.joint_cost, ``Policy.joint_ac] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
