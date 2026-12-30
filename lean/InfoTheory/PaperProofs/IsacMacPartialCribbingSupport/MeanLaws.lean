import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Packing
variable {X Y I : Type} [Fintype X] [Fintype Y] (P : ProbDist X) (Q : ProbDist Y)

theorem mean_congr {f g : X → ℝ} (he : ∀ x, 0 < P.pmf x → f x = g x) :
    mean P f = mean P g := by
  apply sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  rw [he x h]

theorem mean_le {f g : X → ℝ} (h : ∀ x, 0 < P.pmf x → f x ≤ g x) :
    mean P f ≤ mean P g := by
  apply sum_le_sum
  intro x _
  rcases (P.nonneg x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x he) he.le

theorem mean_const (c : ℝ) : mean P (fun _ => c) = c := by
  rw [mean,← sum_mul,P.sum_one,one_mul]

theorem mean_swap (f : X → Y → ℝ) :
    mean P (fun x => mean Q (f x)) = mean Q (fun y => mean P (fun x => f x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem mean_sum (s : Finset I) (f : I → X → ℝ) :
    mean P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean P (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.mean_congr, ``Packing.mean_le, ``Packing.mean_const, ``Packing.mean_swap, ``Packing.mean_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
