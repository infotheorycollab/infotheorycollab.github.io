import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FalseScore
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

abbrev channelAt (x : A) (y : B) (z : Fin U.n × X × Y) := C.W x y z.2

def experiment := join (C.a.prod C.b) (fun s => join (input U) (channelAt C U s.1 s.2))

def readScore (f : A → B → Fin U.n × X × Y → O → ℝ)
    (z : (A × B) × (Fin U.n × X × Y) × O) :=
  f z.1.1 z.1.2 z.2.1 z.2.2

theorem private_mean {T : Type} (s : X × Y → T) :
    mean (experiment C U) (fun z => log2 (readScore U (privateMetric C U s) z)) =
      C.cut U s := by
  let F := fun (x : A) (y : B) (i : Fin U.n) => gain (U.atLabel i) (C.W x y) s
  have e : mean (experiment C U) (fun z => log2 (readScore U (privateMetric C U s) z)) =
      mean C.a (fun x => mean C.b (fun y => mean U.w (F x y))) := by
    rw [experiment,join_mean,prod_mean]
    refine mean_congr _ fun x _ => mean_congr _ fun y _ => ?_
    rw [join_mean,input,join_mean]
    rfl
  rw [e]
  have h (x : A) := mean_swap C.b U.w (F x)
  simp_rw [h]
  exact mean_swap C.a U.w (fun x i => mean C.b (fun y => F x y i))

theorem full_mean :
    mean (experiment C U) (fun z => log2 (readScore U (fullMetric C U) z)) =
      C.joint U := by
  rw [experiment,join_mean,prod_mean]
  refine mean_congr C.a fun x _ => mean_congr C.b fun y _ => ?_
  rw [join_mean,input,join_mean]
  exact cloud_mean U (fun u => mean (C.W x y u)
    (fun o => log2 (density U.law (C.W x y) (fun _ => ()) u o)))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.experiment, ``Packing.readScore, ``Packing.private_mean, ``Packing.full_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
