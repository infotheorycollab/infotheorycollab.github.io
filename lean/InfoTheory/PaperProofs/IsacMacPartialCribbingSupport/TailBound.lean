import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Decode Filter Topology
open scoped Classical
namespace Packing
variable {A : Type} [Fintype A] (P : ProbDist A) (f : A → ℝ)

def lowerTail (r : ℝ) (m : ℕ) :=
  mean (iidDist P m) (fun x => fault ((m:ℝ)*r ≤ ∑ i, f (x i)))

theorem tail_bound {r : ℝ} (h : r < mean P f) (m : ℕ) (hm : 0 < m) :
    lowerTail P f r m ≤ (variance P f / (mean P f - r)^2) / m := by
  let D := (m:ℝ) * (mean P f - r)
  have hd : 0 < D := mul_pos (by positivity) (sub_pos.mpr h)
  have hx (x : Fin m → A) :
      fault ((m:ℝ)*r ≤ ∑ i, f (x i)) * D^2 ≤ ((∑ i, f (x i)) - m * mean P f)^2 := by
    unfold fault
    split
    · rw [zero_mul]; exact sq_nonneg _
    · rename_i h'
      rw [one_mul,← neg_sq ((∑ i, f (x i)) - m * mean P f)]
      apply pow_le_pow_left₀ hd.le
      unfold D
      linarith
  have he : lowerTail P f r m * D^2 ≤ m * variance P f := by
    rw [← centered P f m,lowerTail,mean,mean,sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx x) ((iidDist P m).nonneg x)
  refine (le_div_iff₀ (sq_pos_of_pos hd)).mpr he |>.trans_eq ?_
  unfold D
  have h' := sub_pos.mpr h
  field_simp

theorem tail_limit {r : ℝ} (h : r < mean P f) :
    Tendsto (lowerTail P f r) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x:=variance P f / (mean P f - r)^2)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun m => ?_) ?_
  · exact sum_nonneg fun x _ => mul_nonneg ((iidDist P m).nonneg _) (fault_nonneg _)
  · exact (eventually_gt_atTop 0).mono fun m hm => tail_bound P f h m hm
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.lowerTail, ``Packing.tail_bound, ``Packing.tail_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
