import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MetricMean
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

open Filter Topology

def missCost (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ) :=
  missed (experiment C U) (readScore U f) d

theorem metric_limit (f : A → B → Fin U.n × X × Y → O → ℝ)
    (hf : ∀ x y i v o, 0 < (input U).pmf (i,v) → 0 < (C.W x y v).pmf o → 0 < f x y (i,v) o)
    {d : ℝ} (hd : d < mean (experiment C U) (fun w => log2 (readScore U f w))) :
    Tendsto (missCost C U f d) atTop (𝓝 0) := by
  refine missed_limit _ _ ?_ hd
  rintro ⟨⟨x,y⟩,⟨i,v⟩,o⟩ hw
  change 0 < (C.a.prod C.b).pmf (x,y) * ((input U).pmf (i,v) * (C.W x y v).pmf o) at hw
  have hp := pos_of_mul_pos_right hw ((C.a.prod C.b).nonneg _)
  exact hf x y i v o (pos_of_mul_pos_left hp ((C.W x y v).nonneg _))
    (pos_of_mul_pos_right hp ((input U).nonneg _))

theorem private_limit {T : Type} [Fintype T] (s : X × Y → T) {d : ℝ} (hd : d < C.cut U s) :
    Tendsto (missCost C U (privateMetric C U s) d) atTop (𝓝 0) := by
  apply metric_limit
  · intro x y i v o hv ho
    exact density_pos (U.atLabel i) (C.W x y) s v o
      (pos_of_mul_pos_right hv (U.w.nonneg i)) ho
  · rwa [private_mean]

theorem full_limit {d : ℝ} (hd : d < C.joint U) :
    Tendsto (missCost C U (fullMetric C U) d) atTop (𝓝 0) := by
  apply metric_limit
  · intro x y i v o hv ho
    apply density_pos U.law (C.W x y) _ v o _ ho
    exact hv.trans_le (single_le_sum (f:=fun i => U.w.pmf i * (U.atLabel i).pmf v)
      (fun i _ => mul_nonneg (U.w.nonneg i) ((U.atLabel i).nonneg _)) (mem_univ i))
  · rwa [full_mean]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.missCost, ``Packing.metric_limit, ``Packing.private_limit, ``Packing.full_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
