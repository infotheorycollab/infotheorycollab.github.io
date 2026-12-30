import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaxBlock
import Mathlib.Analysis.Convex.Jensen

/-! Average all shifts of a nonstationary input. Concavity of finite
information controls the information in every fixed window. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

def empirical (p : Law) (N : ℕ) (w : List Bool) :=
  ∑ i ∈ range N, (N:ℝ)⁻¹ * advance p i w

variable {N : ℕ} {p : Law}

theorem empirical_process (hp : Process p) (hn : 0 < N) : Process (empirical p N) := by
  have ht : (N:ℝ) ≠ 0 := by positivity
  constructor
  · simp [empirical,fun i => (hp.move i).start,ht]
  · exact fun _ => sum_nonneg fun i _ => mul_nonneg (by positivity) ((hp.move i).nn _)
  · intro w
    simp only [empirical,← sum_add_distrib,← mul_add,fun i => (hp.move i).right w]

theorem empirical_mix (p : Law) (d : ℝ) (N m : ℕ) (y : List Bool) :
    mixture (empirical p N) d m y =
    ∑ i ∈ range N, (N:ℝ)⁻¹ * mixture (advance p i) d m y := by
  simp only [mixture,empirical,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem empirical_info {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
    (hp : Process p) (hn : 0 < N) (m : ℕ) :
    (∑ i ∈ range N, info (advance p i) d m) / N ≤ info (empirical p N) d m := by
  have hw : ∑ _i ∈ range N, (N:ℝ)⁻¹ = 1 := by simp [show (N:ℝ) ≠ 0 by positivity]
  have hh (y : Out m) := concaveOn_negMulLog.le_map_sum (p :=
    fun i => mixture (advance p i) d m (wordOf y)) (fun _ _ => by positivity) hw
    (fun i _ => mix_nonneg hd hu ((hp.move i).good m) _)
  simp only [smul_eq_mul,← empirical_mix] at hh
  rw [div_eq_inv_mul,mul_sum,← continuousInfo_eq hd hu ((empirical_process hp hn).good m)]
  simp only [← continuousInfo_eq hd hu ((hp.move _).good m),continuousInfo,mul_sub,
    sum_sub_distrib,mul_sum]
  apply sub_le_sub
  · rw [sum_comm]
    exact sum_le_sum (fun y _ => hh y)
  · rw [sum_comm (s := range N)]
    simp only [empirical,sum_mul,mul_assoc]
    apply sum_le_sum
    intro x _
    exact le_of_eq sum_comm

open Lean in
run_cmd do
  for nm in #[``empirical_process,``empirical_mix,``empirical_info] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
