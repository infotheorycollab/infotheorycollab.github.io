import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Dismiss
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BallotRisk
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WrongCloud
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
  (l : L) (r : R) (w : Candidates I J K)
  (a : Fin m → A) (b : Fin m → B)

abbrev Table (U : Cloud X Y) (I L R J K : Type) := I → Layer U L R J K

abbrev tables (I L R J K : Type) [Fintype I] [Fintype L] [Fintype R] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] :=
  family I (layer U C.g C.h L R J K)

def symbol (s : Table U I L R J K) :=
  ((s w.1).1,letter U l r w.2.1 w.2.2 (s w.1))

def input := join U.w U.atLabel

theorem input_law :
    (tables C U I L R J K).map (symbol U l r w) = input U := by
  apply law_of_mean
  intro F
  rw [input,join_mean]
  refine (one_mean (layer U C.g C.h L R J K) w.1
    (fun v => F (v.1,letter U l r w.2.1 w.2.2 v))).trans ?_
  exact letter_mean U C.g C.h l r w.2.1 w.2.2 (fun i z => F (i,z))

def noiseLaw (i : Fin m) (s : Table U I L R J K) :=
  C.W (a i) (b i) (symbol U l r w s).2

def sample := piProdDist (fun i => join (tables C U I L R J K) (noiseLaw C U l r w a b i))

def score (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ)
    (s : Fin m → Table U I L R J K × O) :=
  accepts d (fun i => f (a i) (b i) (symbol U l r w (s i).1) (s i).2)

theorem true_score (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ) :
    riskOf (sample C U l r w a b) (score U l r w a b f d) =
    conditionalMiss (input U) (fun u v z => C.W u v z.2) f d a b := by
  exact mean_project (fun i => join (tables C U I L R J K) (noiseLaw C U l r w a b i))
    (fun i => join (input U) (fun z => C.W (a i) (b i) z.2))
    (fun x => (symbol U l r w x.1,x.2))
    (fun i => join_map _ _ _ (input_law C U l r w) (fun z => C.W (a i) (b i) z.2))
    (fun v => fault (accepts d (fun i => f (a i) (b i) (v i).1 (v i).2)))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.symbol, ``Packing.input, ``Packing.input_law, ``Packing.noiseLaw, ``Packing.sample, ``Packing.score, ``Packing.true_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
