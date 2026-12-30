import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Redraw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PairMean
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X G J : Type} [Fintype X] [Fintype G] [Fintype J] [DecidableEq J]
  (P : ProbDist X) (g : X → G)

def satellites (J : Type) [Fintype J] [DecidableEq J] :=
  (join P (fun x => family J (redraw P g x))).map Prod.snd

theorem satellite_mean (f : (J → X) → ℝ) :
    mean (satellites P g J) f =
      mean P (fun x => mean (family J (redraw P g x)) f) :=
  (project_mean _ Prod.snd f).trans (join_mean _ _ _)

theorem sat_true (j : J) (f : X → ℝ) :
    mean (satellites P g J) (fun x => f (x j)) = mean P f := by
  rw [satellite_mean]
  simp_rw [one_mean]
  exact redraw_mean _ _ _

theorem sat_pair {j k : J} (h : j ≠ k) (f : X → X → ℝ) :
    mean (satellites P g J) (fun x => f (x j) (x k)) =
      mean P (fun a => mean (redraw P g a) (f a)) := by
  rw [satellite_mean]
  simp_rw [pair_mean _ h]
  conv_rhs => rw [← redraw_mean P g]
  refine mean_congr _ fun x hx => mean_congr _ fun a ha => ?_
  rw [redraw_same P g (redraw_tag P g x a hx ha)]

theorem sat_tag (j k : J) (x : J → X) (hx : 0 < (satellites P g J).pmf x) :
    g (x j) = g (x k) := by
  by_cases h : j = k
  · rw [h]
  let f := fun a b => Decode.fault (g a = g b)
  have hz : mean (satellites P g J) (fun x => f (x j) (x k)) = 0 := by
    rw [sat_pair P g h]
    refine (mean_congr P (g:=fun _ => 0) ?_).trans (mean_const _ _)
    intro a ha
    refine (mean_congr _ (g:=fun _ => 0) ?_).trans (mean_const _ _)
    intro b hb
    simp [f,Decode.fault,redraw_tag P g a b ha hb]
  by_contra hn
  have he := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun w => (satellites P g J).pmf w * f (w j) (w k))
    (fun w _ => mul_nonneg ((satellites P g J).nonneg _) (Decode.fault_nonneg _))).mp hz x
    (mem_univ x)
  simp [f,Decode.fault,hn,hx.ne'] at he
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.satellites, ``Packing.satellite_mean, ``Packing.sat_true, ``Packing.sat_pair, ``Packing.sat_tag] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
