import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! Exact comparisons of the two multiplier seed coefficients with the Rao bound. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Ratios of the leading seed rates to the Rao lower coefficient. -/
theorem seedComparison_ratios {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    let a := Real.sqrt (2 * Real.log 2)
    let rao := (p + 1) * Real.log 2
    ((2 * Real.log 2) * p) / rao = 2 * p / (p + 1) ∧
    ((2 * Real.log 2 + a / c) * p) / rao =
      (2 * p / (p + 1)) * (1 + 1 / (c * a)) := by
  intro a rao
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp1 : 0 < p + 1 := by linarith only [hp]
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hsq : a ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have hlog_eq : Real.log 2 = a ^ 2 / 2 := by linarith only [hsq]
  dsimp only [rao]
  rw [hlog_eq]
  constructor <;> field_simp [hp1.ne', hc.ne', ha.ne']

/-- The two-sided ratio at `p = 4, c = 8` is strictly below the decimal
bound stated in the seed comparison. -/
theorem seedComparison_example :
    (2 * (4 : ℝ) / (4 + 1)) *
      (1 + 1 / (8 * Real.sqrt (2 * Real.log 2))) < 177 / 100 ∧
    (177 : ℝ) / 100 < 2 := by
  let a := Real.sqrt (2 * Real.log 2)
  have hlog : (200 : ℝ) / 289 < Real.log 2 :=
    (by norm_num : (200 : ℝ) / 289 < 0.6931471803).trans Real.log_two_gt_d9
  have ha : (20 : ℝ) / 17 < a := by
    dsimp only [a]
    apply (Real.lt_sqrt (by norm_num)).2
    linarith only [hlog]
  have hden : 0 < 8 * a := mul_pos (by norm_num) (by linarith only [ha])
  have hinv : 1 / (8 * a) < 17 / 160 := by
    apply (div_lt_iff₀ hden).2
    linarith only [ha]
  constructor
  · change (2 * (4 : ℝ) / (4 + 1)) * (1 + 1 / (8 * a)) < 177 / 100
    linarith only [hinv]
  · norm_num

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``seedComparison_ratios, ``seedComparison_example] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
