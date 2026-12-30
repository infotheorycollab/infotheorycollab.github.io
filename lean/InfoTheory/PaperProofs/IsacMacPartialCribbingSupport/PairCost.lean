import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Record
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

open Known.Operational Bridge

def toll (b : Bool) (v : Node R S X Y G H) :=
  if b then shannonEntropy (v.py.map P.h) else shannonEntropy (v.px.map P.g)

theorem tag_left (i : Fin n) :
    shannonEntropy (p.map (P.leftTag l i)) = shannonEntropy ((p.map (P.f i l)).map P.g) := by
  unfold leftTag
  rw [← map_comp_eq,shannonEntropy_map_of_injective _ (Fintype.equivFin G).injective,
    map_comp_eq]

theorem tag_right (i : Fin n) :
    shannonEntropy (q.map (P.rightTag l i)) = shannonEntropy ((q.map (P.k i l)).map P.h) := by
  unfold rightTag
  rw [← map_comp_eq,shannonEntropy_map_of_injective _ (Fintype.equivFin H).injective,
    map_comp_eq]

theorem pair_cost (b : Bool) (i : Fin n) (is : List (Fin n)) :
    charge b (P.tree z (i::is) p q l) p q =
    (if b then shannonEntropy ((q.map (P.k i l)).map P.h)
      else shannonEntropy ((p.map (P.f i l)).map P.g)) +
      fork p q (P.leftTag l i) (P.rightTag l i) (fun a k =>
        charge b (P.after p q l z i is a k)
          (Observe.posterior p (P.leftTag l i) a) (Observe.posterior q (P.rightTag l i) k)) := by
  rw [tree]
  simp only [schedule]
  simp only [charge,charge_relabel,mul_add,sum_add_distrib,after,fork,← sum_mul,
    ProbDist.sum_one,one_mul,tag_left,tag_right]
  cases b <;> simp
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.toll, ``Policy.tag_left, ``Policy.tag_right, ``Policy.pair_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
