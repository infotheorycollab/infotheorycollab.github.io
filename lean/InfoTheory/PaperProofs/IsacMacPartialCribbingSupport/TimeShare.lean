import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
open scoped Classical
variable {R S X Y G H : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype Y]
  [Fintype G] [Fintype H] {n : ℕ}

namespace Policy
variable (P : Policy R S X Y G H n) (p : ProbDist R) (q : ProbDist S) (l : List (G × H))

variable (z : Fin n → Node R S X Y G H)

variable [NeZero n]

abbrev index (R S : Type) (n : ℕ) := R × S × Fin n

def component (v : index R S n) :=
  P.history p q l z (List.finRange n) v.1 v.2.1 v.2.2

def uniformTime (n : ℕ) [NeZero n] : ProbDist (index R S n) := p.prod (q.prod ProbDist.uniform)

def cloud : Cloud X Y where
  n := Fintype.card (index R S n)
  w := (uniformTime (n:=n) p q).map (Fintype.equivFin _)
  x i := (P.component p q l z ((Fintype.equivFin _).symm i)).px
  y i := (P.component p q l z ((Fintype.equivFin _).symm i)).py

theorem time_share (F : ProbDist X → ProbDist Y → ℝ) :
    let U := P.cloud p q l z
    U.avg (fun i => F (U.x i) (U.y i)) =
    P.visits p q l z (List.finRange n) (fun _ v _ _ => F v.px v.py) / n := by
  intro U
  have ht : (List.finRange n).toFinset = univ := by ext; simp
  unfold Cloud.avg
  dsimp only [U,cloud]
  refine Eq.trans (project_mean (uniformTime p q n) (Fintype.equivFin _) (fun i =>
    F (P.component p q l z ((Fintype.equivFin _).symm i)).px
      (P.component p q l z ((Fintype.equivFin _).symm i)).py)) ?_
  simp only [Equiv.symm_apply_apply,uniformTime,ProbDist.prod,Fintype.sum_prod_type,component,
    ProbDist.uniform,Fintype.card_fin,visits,ht,average,sum_div,div_eq_mul_inv,one_mul,
    mul_sum,sum_mul,mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
  ring
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.component, ``Policy.uniformTime, ``Policy.cloud, ``Policy.time_share] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
