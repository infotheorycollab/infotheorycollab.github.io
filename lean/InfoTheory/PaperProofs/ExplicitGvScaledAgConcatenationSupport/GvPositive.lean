import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The binary GV quantity is positive at a relative distance below one half. -/
theorem RGV_pos_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : 0 < RGV δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := balanceDeficit_eq_log_mul_RGV (b := 1 - 2 * δ)
    (by linarith only [hδ1]) (by linarith only [hδ0])
  rw [balanceDeficit, show (1 - (1 - 2 * δ)) / 2 = δ by ring] at hB
  have hEnt : Real.binEntropy δ < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by simpa only [one_div] using hδ1.ne)
  have h := sub_pos.mpr hEnt
  rw [hB] at h
  exact pos_of_mul_pos_right h hl.le

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``RGV_pos_of_lt_half
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for RGV_pos_of_lt_half: {axioms}"
