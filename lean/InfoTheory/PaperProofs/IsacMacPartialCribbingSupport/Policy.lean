import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Relabel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
open scoped Classical
variable {R S X Y G H : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype Y]
  [Fintype G] [Fintype H] {n : ℕ}

structure Policy (R S X Y G H : Type) (n : ℕ) where
  g : X → G
  h : Y → H
  f : Fin n → List (G × H) → R → X
  k : Fin n → List (G × H) → S → Y

structure Node (R S X Y G H : Type) [Fintype X] [Fintype Y] where
  px : ProbDist X
  py : ProbDist Y
  f : R → X
  k : S → Y
  obs : G × H

namespace Policy
variable (P : Policy R S X Y G H n) (p : ProbDist R) (q : ProbDist S) (l : List (G × H))

def leftTag (i : Fin n) := Fintype.equivFin G ∘ P.g ∘ P.f i l
def rightTag (i : Fin n) := Fintype.equivFin H ∘ P.h ∘ P.k i l
def pairTag (a : Fin (Fintype.card G)) (b : Fin (Fintype.card H)) :=
  ((Fintype.equivFin G).symm a,(Fintype.equivFin H).symm b)

def node (i : Fin n) (v : G × H) : Node R S X Y G H :=
  ⟨p.map (P.f i l),q.map (P.k i l),P.f i l,P.k i l,v⟩

def schedule : List (Fin n) → List Bool
  | [] => []
  | _::is => false :: true :: schedule is

theorem turns (is : List (Fin n)) : (schedule is).length = 2 * is.length := by
  induction is <;> simp_all [schedule] <;> omega

variable (z : Fin n → Node R S X Y G H)

def tree : (is : List (Fin n)) → ProbDist R → ProbDist S → List (G × H) →
    Dialogue R S (Fin n → Node R S X Y G H) (schedule is)
  | [],_,_,_ => .endAt z
  | i::is,a,b,t =>
    .left (P.leftTag t i) fun j => .right (P.rightTag t i) fun k =>
      let v := pairTag (G:=G) (H:=H) j k
      relabel (fun w => Function.update w i (P.node a b t i v))
        (tree is (Observe.posterior a (P.leftTag t i) j)
          (Observe.posterior b (P.rightTag t i) k) (v::t))

end Policy
open Lean in
run_cmd do
  for n in #[``Policy.leftTag, ``Policy.rightTag, ``Policy.pairTag, ``Policy.node, ``Policy.schedule, ``Policy.turns, ``Policy.tree] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
