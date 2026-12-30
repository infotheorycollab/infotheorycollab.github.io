import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameGuess
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskCoupling
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
variable {n h : ℕ} [NeZero h] {q : ℝ}

theorem framePrior_pmf (hq : q ∈ Interior) (z : FrameState h n) :
    (framePrior hq h n).pmf z = (masks hq n).pmf z.2 / h := by
  simp only [framePrior,ProbDist.prod,ProbDist.uniform,Fintype.card_fin]
  ring

theorem frameResample_average (hq : q ∈ Interior) (j : ℕ)
    (hj : 0 < fiberMass (framePrior hq h n) frameLabel j) (f : FrameState h n → ℝ) :
    (∑ z, (fiberLaw (framePrior hq h n) frameLabel j).pmf z *
      ∑ u, (sampleMasks hq n (count z.2)).pmf u * f (z.1,repair (count z.2) u)) =
      ∑ z, (fiberLaw (framePrior hq h n) frameLabel j).pmf z * f z := by
  let P := framePrior hq h n
  apply mul_left_cancel₀ hj.ne'
  rw [Finset.mul_sum,Finset.mul_sum]
  simp only [← mul_assoc,fiber_weight]
  simp only [Fintype.sum_prod_type,framePrior_pmf,frameLabel]
  apply Finset.sum_congr rfl
  intro r _
  have hu (k : ℕ) (hk : k ≤ n) :
      (∑ u, (sampleMasks hq n k).pmf u * f (r,repair k u)) =
      ∑ u, (sampleMasks hq n k).pmf u * f (r,u) :=
    repair_mean hq hk (fun u => f (r,u))
  simp_rw [hu _ (count_le _)]
  have hf := sample_disintegrate hq (fun k u =>
    if disp r k = j then f (r,u) else 0)
  apply mul_left_cancel₀ (show (h:ℝ) ≠ 0 by exact Nat.cast_ne_zero.mpr (NeZero.ne h))
  rw [Finset.mul_sum,Finset.mul_sum]
  convert hf using 1
  · apply Finset.sum_congr rfl
    intro a _
    split <;> rename_i ha
    · field_simp [Nat.cast_ne_zero.mpr (NeZero.ne h)] <;> ring
    · simp [ha]
  · apply Finset.sum_congr rfl
    intro a _
    split <;> rename_i ha
    · field_simp [Nat.cast_ne_zero.mpr (NeZero.ne h)] <;> ring
    · simp [ha]

end

run_cmd do
  for result in #[``framePrior_pmf, ``frameResample_average] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
