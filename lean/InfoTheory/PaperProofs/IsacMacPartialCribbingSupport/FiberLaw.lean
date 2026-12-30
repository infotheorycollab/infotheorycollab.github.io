import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Information
import InfoTheory.Bridge.Mathlib
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G : Type} (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) (x : X)

theorem mass_lower (y : Y) : p.pmf x * (W x).pmf y ≤ jointMass p W g x y := by
  unfold jointMass
  simpa using single_le_sum (f:=fun u => if g u = g x then p.pmf u * (W u).pmf y else 0)
    (fun u _ => by split <;> [exact mul_nonneg (p.nonneg u) ((W u).nonneg y);exact le_rfl])
    (mem_univ x)

theorem fiber_lower : p.pmf x ≤ fiber p g x := by
  unfold fiber
  simpa using single_le_sum (f:=fun u => if g u = g x then p.pmf u else 0)
    (fun u _ => by split <;> [exact p.nonneg u;exact le_rfl]) (mem_univ x)

theorem mass_sum : ∑ y, jointMass p W g x y = fiber p g x := by
  unfold jointMass fiber
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : g u = g x <;> simp [h,← mul_sum,ProbDist.sum_one]

def fiberLaw (hx : 0 < p.pmf x) : ProbDist Y where
  pmf y := jointMass p W g x y / fiber p g x
  nonneg y := div_nonneg ((mul_nonneg hx.le ((W x).nonneg y)).trans (mass_lower p W g x y))
    (hx.le.trans (fiber_lower p g x))
  sum_one := by
    rw [← sum_div,mass_sum,div_self (hx.trans_le (fiber_lower p g x)).ne']

theorem dominates (hx : 0 < p.pmf x) : AbsCont (W x) (fiberLaw p W g x hx) := by
  intro y h
  by_contra hy
  exact (div_pos ((mul_pos hx (lt_of_le_of_ne ((W x).nonneg y) (Ne.symm hy))).trans_le
    (mass_lower p W g x y)) (hx.trans_le (fiber_lower p g x))).ne' h

open Lean in
run_cmd do
  for n in #[``mass_lower, ``fiber_lower, ``mass_sum, ``fiberLaw, ``dominates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
