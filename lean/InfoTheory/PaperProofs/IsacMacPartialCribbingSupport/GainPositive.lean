import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FiberLaw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G : Type} (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) (x : X)

theorem fiber_kl (hx : 0 < p.pmf x) :
    (∑ y, (W x).pmf y * log2 ((W x).pmf y * fiber p g x / jointMass p W g x y)) =
      klDivergence (W x) (fiberLaw p W g x hx) := by
  unfold klDivergence
  refine sum_congr rfl fun y _ => ?_
  split
  · rename_i h
    rw [le_antisymm h ((W x).nonneg y),zero_mul]
  · simp only [fiberLaw,div_div_eq_mul_div]

theorem gain_nonneg : 0 ≤ gain p W g := by
  apply sum_nonneg
  intro u _
  rcases (p.nonneg u).eq_or_lt with h|h
  · rw [← h,zero_mul]
  rw [fiber_kl p W g u h]
  exact mul_nonneg h.le (Bridge.klDivergence_nonneg _ _ (dominates p W g u h))

theorem stateGain_nonneg (a : ProbDist A) (b : ProbDist B) (V : A → B → X → ProbDist Y) :
    0 ≤ stateGain a b p V g :=
  sum_nonneg fun i _ => mul_nonneg (a.nonneg i) (sum_nonneg fun j _ =>
    mul_nonneg (b.nonneg j) (gain_nonneg p (V i j) g))

namespace Channel
variable {H O : Type} [Fintype G] [Fintype H] [Fintype O]
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)
theorem cut_nonneg {T : Type} (f : X × Y → T) : 0 ≤ C.cut U f :=
  by unfold cut Cloud.avg; exact sum_nonneg fun i _ => mul_nonneg (U.w.nonneg i) (stateGain_nonneg (U.atLabel i) f C.a C.b C.W)
theorem joint_nonneg : 0 ≤ C.joint U := stateGain_nonneg _ _ _ _ _
end Channel
open Lean in
run_cmd do
  for n in #[``fiber_kl, ``gain_nonneg, ``stateGain_nonneg, ``Channel.cut_nonneg, ``Channel.joint_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
