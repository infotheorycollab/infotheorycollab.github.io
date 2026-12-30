import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

set_option maxHeartbeats 500000 in
private theorem log_one_sub_cubic_remainder {x : ℝ} (hx : |x| < 1) :
    |x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x)| ≤ |x| ^ 4 / (1 - |x|) := by
  have hSeries : (∑ i ∈ Finset.range 3, x ^ (i + 1) / (i + 1)) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  simpa only [hSeries] using Real.abs_log_sub_add_sum_range_le hx 3

set_option maxHeartbeats 500000 in
private theorem log_balance_remainder {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ 1 / 2) :
    |s ^ 2 - ((1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s))| ≤
      5 * s ^ 4 := by
  let rMinus := s + s ^ 2 / 2 + s ^ 3 / 3 + Real.log (1 - s)
  let rPlus := -s + s ^ 2 / 2 - s ^ 3 / 3 + Real.log (1 + s)
  have hsabs : |s| < 1 := by rw [abs_of_nonneg hs]; linarith
  have hnsabs : |(-s)| < 1 := by simpa only [abs_neg] using hsabs
  have hminus : |rMinus| ≤ s ^ 4 / (1 - s) := by
    simpa only [rMinus, abs_of_nonneg hs] using log_one_sub_cubic_remainder hsabs
  have hsquare : (-s) ^ 2 = s ^ 2 := by ring
  have hcube : (-s) ^ 3 = -(s ^ 3) := by ring
  have hplus : |rPlus| ≤ s ^ 4 / (1 - s) := by
    simpa only [rPlus, hsquare, hcube, neg_div, ← sub_eq_add_neg, sub_neg_eq_add,
      abs_neg, abs_of_nonneg hs] using log_one_sub_cubic_remainder hnsabs
  have hLeft : 0 ≤ 1 - s := by linarith only [hhalf]
  have hRight : 0 ≤ 1 + s := by linarith only [hs]
  have hPow : 0 ≤ s ^ 4 := pow_nonneg hs 4
  have hHalfDen : (1 / 2 : ℝ) ≤ 1 - s := by linarith only [hhalf]
  have hdiv : s ^ 4 / (1 - s) ≤ 2 * s ^ 4 := by
    calc
      _ ≤ s ^ 4 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left hPow (by norm_num) hHalfDen
      _ = _ := by ring
  have hLeftBound : (1 - s) * |rMinus| ≤ (1 - s) * (2 * s ^ 4) :=
    mul_le_mul_of_nonneg_left (hminus.trans hdiv) hLeft
  have hRightBound : (1 + s) * |rPlus| ≤ (1 + s) * (2 * s ^ 4) :=
    mul_le_mul_of_nonneg_left (hplus.trans hdiv) hRight
  have hpoly : (1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s) - s ^ 2 =
      (1 - s) * rMinus + (1 + s) * rPlus + 2 / 3 * s ^ 4 := by
    dsimp [rMinus, rPlus]
    ring
  rw [abs_sub_comm, hpoly]
  calc
    _ ≤ (|(1 - s) * rMinus| + |(1 + s) * rPlus|) + |2 / 3 * s ^ 4| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ (1 - s) * (2 * s ^ 4) + (1 + s) * (2 * s ^ 4) + 2 / 3 * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hLeft, abs_of_nonneg hRight,
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hPow)]
      exact add_le_add (add_le_add hLeftBound hRightBound) (le_refl (2 / 3 * s ^ 4))
    _ = (14 / 3 : ℝ) * s ^ 4 := by ring
    _ ≤ 5 * s ^ 4 := mul_le_mul_of_nonneg_right (by norm_num : (14 / 3 : ℝ) ≤ 5) hPow

/-- The balance ratio at displacement `s` from the center has a uniform
fourth-order error after subtracting its constant and quadratic terms. -/
theorem balance_log_expansion {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ 1 / 2) :
    |2 * (2 * Real.log 2 - (1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) /
        (Real.log 2 * (1 - s ^ 2)) - (4 + (4 - 2 / Real.log 2) * s ^ 2)| ≤
      48 * s ^ 4 := by
  let L := Real.log 2
  let E := s ^ 2 - ((1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s))
  have hL₀ : 1 / 2 ≤ L := by dsimp [L]; linarith [Real.log_two_gt_d9]
  have hL₁ : L ≤ 1 := by dsimp [L]; linarith [Real.log_two_lt_d9]
  have hleft : 0 ≤ 1 / 2 - s := by linarith
  have hright : 0 ≤ 1 / 2 + s := by linarith
  have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith only [mul_nonneg hleft hright]
  have hHalfDen : (1 / 2 : ℝ) ≤ 1 - s ^ 2 := by linarith only [hsq]
  have hL_nonneg : 0 ≤ L := by linarith only [hL₀]
  have hden : 1 / 4 ≤ L * (1 - s ^ 2) := by
    calc
      1 / 4 = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hL₀ hHalfDen (by norm_num) hL_nonneg
  have hden_pos : 0 < L * (1 - s ^ 2) := by linarith
  have hE : |E| ≤ 5 * s ^ 4 := log_balance_remainder hs hhalf
  have hrewrite :
      2 * (2 * L - (1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) /
        (L * (1 - s ^ 2)) - (4 + (4 - 2 / L) * s ^ 2) =
      (2 * E + (4 * L - 2) * s ^ 4) / (L * (1 - s ^ 2)) := by
    dsimp [E]
    field_simp [show L ≠ 0 by linarith, show 1 - s ^ 2 ≠ 0 by linarith]
    <;> ring
  change |2 * (2 * L - (1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) /
      (L * (1 - s ^ 2)) - (4 + (4 - 2 / L) * s ^ 2)| ≤ 48 * s ^ 4
  rw [hrewrite, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    _ ≤ |2 * E| + |(4 * L - 2) * s ^ 4| := abs_add_le _ _
    _ ≤ 12 * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (show 0 ≤ 4 * L - 2 by linarith), abs_of_nonneg (pow_nonneg hs 4)]
      have hproduct := mul_le_mul_of_nonneg_right (show 4 * L - 2 ≤ 2 by linarith)
        (pow_nonneg hs 4)
      linarith only [hE, hproduct]
    _ ≤ 48 * s ^ 4 * (L * (1 - s ^ 2)) := by
      simpa only [show 48 * s ^ 4 * (1 / 4 : ℝ) = 12 * s ^ 4 by ring] using
        mul_le_mul_of_nonneg_left hden (show 0 ≤ 48 * s ^ 4 by positivity)

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``balance_log_expansion do
    unless ax ∈ allowed do
      throwError "balance_log_expansion uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
