import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RedrawPair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]
    (P : ProbDist X) (W : X → ProbDist Y) (g : X → G)

def density (x : X) (y : Y) :=
  (W x).pmf y * fiber P g x / jointMass P W g x y

theorem density_pos (x : X) (y : Y) (hx : 0 < P.pmf x) (hy : 0 < (W x).pmf y) :
    0 < density P W g x y :=
  div_pos (mul_pos hy (hx.trans_le (fiber_lower P g x)))
    ((mul_pos hx hy).trans_le (mass_lower P W g x y))

theorem density_nonneg (x : X) (y : Y) : 0 ≤ density P W g x y :=
  div_nonneg (mul_nonneg ((W x).nonneg _) ((P.nonneg _).trans (fiber_lower P g x)))
    ((mul_nonneg (P.nonneg _) ((W x).nonneg _)).trans (mass_lower P W g x y))

theorem density_mean (x : X) (hx : 0 < P.pmf x) (y : Y) :
    mean (redraw P g x) (fun z => density P W g z y) ≤ 1 := by
  let v := jointMass P W g x y
  calc
    _ = ∑ z, (if g z = g x then P.pmf z * (W z).pmf y else 0) / v := by
      refine sum_congr rfl fun z _ => ?_
      have hm := redraw_mass P g x z
      by_cases h : g z = g x
      · rw [ite_eq_left h] at hm ⊢
        have e : fiber P g z = fiber P g x := by simp [fiber,h]
        have e' : jointMass P W g z y = v := by simp [v,jointMass,h]
        change (redraw P g x).pmf z * density P W g z y = _
        unfold density
        rw [e,e',← hm]
        ring
      · rw [ite_eq_right h] at hm ⊢
        have hz := (mul_eq_zero.mp hm).resolve_left (hx.trans_le (fiber_lower P g x)).ne'
        rw [hz,zero_mul,zero_div]
    _ = v / v := by rw [← sum_div];rfl
    _ ≤ 1 := by by_cases hv : v = 0 <;> simp [hv]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.density, ``Packing.density_pos, ``Packing.density_nonneg, ``Packing.density_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
