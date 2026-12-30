import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Satellites
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X Y G H L R J K : Type}
  [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K]
  (U : Cloud X Y) (g : X → G) (h : Y → H)

abbrev Layer (U : Cloud X Y) (L R J K : Type) :=
  Fin U.n × (L → J → X) × (R → K → Y)

def layer (L R J K : Type) [Fintype L] [Fintype R] [Fintype J] [Fintype K]
    [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] :
    ProbDist (Layer U L R J K) :=
  join U.w (fun i => (family L (satellites (U.x i) g J)).prod
    (family R (satellites (U.y i) h K)))

def letter (l : L) (r : R) (j : J) (k : K) (v : Layer U L R J K) :=
  (v.2.1 l j,v.2.2 r k)

theorem layer_mean (l : L) (r : R) (f : Fin U.n → (J → X) → (K → Y) → ℝ) :
    mean (layer U g h L R J K) (fun w => f w.1 (w.2.1 l) (w.2.2 r)) =
    mean U.w (fun i => mean (satellites (U.x i) g J) (fun u =>
      mean (satellites (U.y i) h K) (f i u))) := by
  rw [layer,join_mean]
  refine mean_congr _ fun i _ => ?_
  rw [prod_mean]
  refine Eq.trans ?_ (one_mean _ l (fun x => mean (satellites (U.y i) h K) (f i x)))
  exact mean_congr _ fun x _ => one_mean (satellites (U.y i) h K) r (f i (x l))

theorem letter_mean (l : L) (r : R) (j : J) (k : K) (f : Fin U.n → X × Y → ℝ) :
    mean (layer U g h L R J K) (fun w => f w.1 (letter U l r j k w)) =
    mean U.w (fun i => mean (U.atLabel i) (f i)) := by
  refine (layer_mean U g h l r (fun i x y => f i (x j,y k))).trans ?_
  apply mean_congr
  intro i _
  rw [Cloud.atLabel,prod_mean]
  refine Eq.trans ?_ (sat_true (U.x i) g j (fun x => mean (U.y i) (fun y => f i (x,y))))
  exact mean_congr _ fun x _ => sat_true (U.y i) h k (fun y => f i (x j,y))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.layer, ``Packing.letter, ``Packing.layer_mean, ``Packing.letter_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
