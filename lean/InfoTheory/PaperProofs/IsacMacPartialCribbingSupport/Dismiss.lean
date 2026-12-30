import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SampleMean
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Pick
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Decode Filter Topology
open scoped Classical
namespace Packing
variable {X A B O : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype O] {m : ℕ}

def missed (P : ProbDist X) (f : X → ℝ) (r : ℝ) (m : ℕ) :=
  mean (iidDist P m) (fun x => fault (accepts r (fun i => f (x i))))

theorem missed_limit (P : ProbDist X) (f : X → ℝ) (hp : ∀ x, 0 < P.pmf x → 0 < f x)
    {r : ℝ} (h : r < mean P (fun x => log2 (f x))) :
    Tendsto (missed P f r) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail_limit P _ h) (fun m => ?_) (fun m => ?_)
  · exact sum_nonneg fun x _ => mul_nonneg ((iidDist P m).nonneg x) (fault_nonneg _)
  · refine mean_le (iidDist P m) fun x hx => fault_le ?_
    apply accepted
    intro i
    apply hp
    by_contra! he
    have hz : P.pmf (x i) = 0 := le_antisymm he (P.nonneg _)
    have hw : (iidDist P m).pmf x = 0 := prod_eq_zero (mem_univ i) hz
    exact hx.ne' hw

def conditionalMiss (p : ProbDist X) (W : A → B → X → ProbDist O)
    (f : A → B → X → O → ℝ) (r : ℝ) (a : Fin m → A) (b : Fin m → B) :=
  mean (piProdDist (fun i => join p (W (a i) (b i)))) (fun w =>
    fault (accepts r (fun i => f (a i) (b i) (w i).1 (w i).2)))

theorem miss_mean (a : ProbDist A) (b : ProbDist B) (p : ProbDist X)
    (W : A → B → X → ProbDist O) (f : A → B → X → O → ℝ) (r : ℝ) :
    Dialogue.average (iidDist a m) (iidDist b m) (conditionalMiss p W f r) =
      missed (join (a.prod b) (fun s => join p (W s.1 s.2)))
        (fun w => f w.1.1 w.1.2 w.2.1 w.2.2) r m := by
  let k := fun (s : A × B) => join p (W s.1 s.2)
  let F := fun z : Fin m → (A × B) × X × O =>
    fault (accepts r (fun i => f (z i).1.1 (z i).1.2 (z i).2.1 (z i).2.2))
  symm
  refine (zip_mean (fun _ => a.prod b) (fun _ => k) F).trans ?_
  exact zip_mean (fun _ => a) (fun _ _ => b) (fun s =>
    mean (piProdDist (fun i => k (s i))) (fun v => F (fun i => (s i,v i))))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.missed, ``Packing.missed_limit, ``Packing.conditionalMiss, ``Packing.miss_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
