import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TimeShare
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Causal
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Normalized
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

def active := P.history (inputs M n a) (inputs N n b) [] z (List.finRange n)
def induced := P.cloud (inputs M n a) (inputs N n b) [] z

def send (x : Record M A n) (y : Record N B n) (i : Fin n) :=
  let v := P.active z a b x y i
  (v.f x,v.k y)

theorem sample_mean (hc : P.causal) (F : ProbDist X → ProbDist Y → X × Y → A → B → ℝ) :
    let U := P.induced z a b
    average (inputs M n a) (inputs N n b) (fun x y =>
      ∑ i, F (P.active z a b x y i).px (P.active z a b x y i).py
        (P.send z a b x y i) (x.1 i) (y.1 i)) / n =
      U.avg (fun j => forecastMean a b F (U.x j) (U.y j)) := by
  intro U
  have h := P.causal_mean (inputs M n a) (inputs N n b) [] z a b F hc (List.finRange n)
    (List.sortedLT_finRange n).pairwise (fun j _ => fresh_source j a ProbDist.uniform)
    (fun j _ => fresh_source j b ProbDist.uniform)
  have ht : (List.finRange n).toFinset = univ := by ext; simp
  refine Eq.trans ?_ (P.time_share (inputs M n a) (inputs N n b) [] z
    (forecastMean a b F)).symm
  rw [← h]
  simp only [visits,observed,active,send,ht]

end Policy
open Lean in
run_cmd do
  for n in #[``Policy.active, ``Policy.induced, ``Policy.send, ``Policy.sample_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
