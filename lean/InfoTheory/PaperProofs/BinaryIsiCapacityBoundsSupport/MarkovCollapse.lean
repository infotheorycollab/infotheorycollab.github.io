import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.StationaryReduction
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzTools
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzLimit

/-!
# Theorem 3: Sub-Critical Markov Collapse & Critical-Scale Order Bound Components

Self-contained Mathlib proofs (using ONLY `GallagerBlockInput`, zero paper-own `*Input` structures)
for Theorem 3 (`thm:markov-collapse`) in `paper/binary-isi-capacity-bounds/main.tex`:
- `markov_collapse_amgm`: exact AM–GM lower bound for the `s/10 ≤ p ≤ 2s` branch of Theorem 3(1);
- `markov_small_p_and_large_p_collapse`: unconditional proof from `GallagerBlockInput` that every
  stationary process with `p = 0`, `p ≥ 2s`, or `p < s/10` satisfies `J(P) ≤ 2 s² - 4 s³`
  for all `0 < s ≤ 1/16`;
- `critical_scale_algebraic_contradiction`: exact identity
  `(1 - a x)(1 - a (x + 2y)) - (1 - a (x + y))² = -(a y)² < 0` driving Theorem 3(2);
- `sqrt_three_eighths_gt` (in `ScalarKernel.lean`): outward-rounded constant `0.6123 < √(3/8)`.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Pure Algebraic Lemmas for Theorem 3 -/

/-- AM–GM lower bound for the `s/10 ≤ p ≤ 2s` branch of Theorem 3(1):
`2 p s² + (2 s⁴ / p) (1 - c) ≥ 4 s³ - 20 c s³` when `s/10 ≤ p` and `0 ≤ c`. -/
theorem markov_collapse_amgm {s p c : ℝ} (hs : 0 < s) (hp : s / 10 ≤ p) (hc : 0 ≤ c) :
    4 * s ^ 3 - 20 * c * s ^ 3 ≤ 2 * p * s ^ 2 + (2 * s ^ 4 / p) * (1 - c) := by
  have hp_pos : 0 < p := by linarith
  have hamgm : 4 * s ^ 3 ≤ 2 * p * s ^ 2 + 2 * s ^ 4 / p := by
    have hsq : 0 ≤ (p - s) ^ 2 := sq_nonneg _
    have h1 : 4 * s ^ 3 * p ≤ (2 * p * s ^ 2) * p + 2 * s ^ 4 := by nlinarith
    have h2 : (2 * p * s ^ 2 + 2 * s ^ 4 / p) * p = 2 * p * s ^ 2 * p + 2 * s ^ 4 := by
      field_simp [ne_of_gt hp_pos]
    nlinarith
  have herr : (2 * s ^ 4 / p) * c ≤ 20 * c * s ^ 3 := by
    have hdiv : 2 * s ^ 4 / p ≤ 20 * s ^ 3 := by
      rw [div_le_iff₀ hp_pos]; nlinarith [pow_pos hs 3]
    have := mul_le_mul_of_nonneg_right hdiv hc
    linarith
  linarith

/-- Exact algebraic contradiction in Theorem 3(2) (Appendix B.2):
`(1 - a x)(1 - a (x + 2y)) - (1 - a (x + y))² = -(a y)² < 0` for `a > 0, y > 0`. -/
theorem critical_scale_algebraic_contradiction {a x y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (1 - a * x) * (1 - a * (x + 2 * y)) - (1 - a * (x + y)) ^ 2 = -(a * y) ^ 2 ∧
    (1 - a * x) * (1 - a * (x + 2 * y)) - (1 - a * (x + y)) ^ 2 < 0 := by
  have hid : (1 - a * x) * (1 - a * (x + 2 * y)) - (1 - a * (x + y)) ^ 2 = -(a * y) ^ 2 := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have : 0 < (a * y) ^ 2 := sq_pos_of_pos (mul_pos ha hy)
  linarith

/-- Small-`p` `S₂` comparison helper for Theorem 3(1). -/
lemma small_p_S2_step {s p S2 : ℝ} (hs : 0 < s) (hs16 : s ≤ 1 / 16)
    (hp : 0 < p) (hp2s : p < 2 * s) (hS2 : 1 / (3 * p) < S2) :
    2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      2 * p * s ^ 2 + 4 * s ^ 4 * (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
  have hS2_pos : 0 < S2 := lt_trans (by positivity) hS2
  have h1 : S2 ^ 2 * (1 - 24 * s ^ 2) ≤ (S2 - p) ^ 2 := by
    have h6p : 2 * p / S2 < 6 * p ^ 2 := by
      rw [div_lt_iff₀ hS2_pos]
      have := mul_lt_mul_of_pos_left hS2 (show 0 < 6 * p ^ 2 by positivity)
      have hsimp : 6 * p ^ 2 * (1 / (3 * p)) = 2 * p := by field_simp [ne_of_gt hp]; ring
      linarith
    have h24 : 6 * p ^ 2 < 24 * s ^ 2 := by nlinarith
    have hsq : (S2 - p) ^ 2 = S2 ^ 2 * (1 - 2 * p / S2) + p ^ 2 := by
      field_simp [ne_of_gt hS2_pos]; ring
    nlinarith [sq_nonneg S2, sq_nonneg p]
  have h2 : 1 / (3 * (p + 2 * s ^ 2)) < S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3pS : 1 < 3 * p * S2 := by
      have := mul_lt_mul_of_pos_left hS2 (show 0 < 3 * p by positivity)
      have hsimp : 3 * p * (1 / (3 * p)) = 1 := by field_simp [ne_of_gt hp]
      linarith
    have hA : S2 < 3 * p * S2 ^ 2 := by nlinarith
    have hB : 2 * s ^ 2 / (3 * p ^ 2) < 6 * s ^ 2 * S2 ^ 2 := by
      have hsq : 1 / (9 * p ^ 2) < S2 ^ 2 := by
        have : (1 / (3 * p)) ^ 2 < S2 ^ 2 := by nlinarith [show (0 : ℝ) < 1 / (3 * p) by positivity]
        calc 1 / (9 * p ^ 2) = (1 / (3 * p)) ^ 2 := by ring
          _ < S2 ^ 2 := this
      have hlt := mul_lt_mul_of_pos_left hsq (show 0 < 6 * s ^ 2 by positivity)
      have hsimp : 6 * s ^ 2 * (1 / (9 * p ^ 2)) = 2 * s ^ 2 / (3 * p ^ 2) := by
        field_simp [ne_of_gt hp]; ring
      linarith
    linarith
  have h1_24 : 0 < 1 - 24 * s ^ 2 := by nlinarith
  have hfrac : (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    calc (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2))
        = (1 - 24 * s ^ 2) * (1 / (3 * (p + 2 * s ^ 2))) := by ring
      _ ≤ (1 - 24 * s ^ 2) * (S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2))) :=
          mul_le_mul_of_nonneg_left (le_of_lt h2) (le_of_lt h1_24)
      _ = (S2 ^ 2 * (1 - 24 * s ^ 2)) / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by ring
      _ ≤ (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 4 * s ^ 4 by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at hmul
  linarith

/-! ### 2. Unconditional Extreme-`p` Collapse (3 of 4 Regimes of Theorem 3(1)) -/

/-- Unconditional collapse for `p = 0`, `p ≥ 2s`, and `p < s/10` (proved purely from
`GallagerBlockInput` + `ToeplitzLimit` + `ScalarKernel`, zero paper-own `*Input`):
for every stationary process `P` and `0 < s ≤ 1/16`, if `defectProb P < s / 10` or
`2 * s ≤ defectProb P`, then `dicodeInfoRate σsq P ≤ 2 s² - 4 s³`. -/
theorem markov_extreme_p_collapse (G : GallagerBlockInput) {σsq : ℝ}
    (hσ : 0 < σsq) (hs16 : snrS σsq ≤ 1 / 16) (P : StationaryProcess)
    (hp_ext : defectProb P < snrS σsq / 10 ∨ 2 * snrS σsq ≤ defectProb P) :
    dicodeInfoRate σsq P ≤ 2 * (snrS σsq) ^ 2 - 4 * (snrS σsq) ^ 3 := by
  set s := snrS σsq
  have hs_pos : 0 < s := by simp only [s, snrS]; positivity
  set p := defectProb P
  obtain ⟨hp0, _⟩ := defectProb_mem P
  rcases hp_ext with hps10 | hp2s
  · by_cases hp_zero : p = 0
    · rw [zero_defect_rate_proved G hσ P hp_zero]
      nlinarith [sq_pos_of_pos hs_pos]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      have hp2s' : p < 2 * s := by linarith
      have hp_half : p < 1 / 2 := by linarith
      set L : ℕ := Nat.floor (1 / (2 * p))
      have hL_le : (L : ℝ) ≤ 1 / (2 * p) := Nat.floor_le (by positivity)
      have hL_lt : 1 / (2 * p) < (L : ℝ) + 1 := Nat.lt_floor_add_one (1 / (2 * p))
      have hS2 : 1 / (3 * p) < S2_sum p L := S2_sum_gt hp_pos hp_half L hL_le hL_lt
      have hpade := triangular_pade_limit_proved G hσ P L hp_pos hp_half hL_le hL_lt
      have hstep1 := small_p_S2_step hs_pos hs16 hp_pos hp2s' hS2
      have hgt := low_snr_small_p_gt_four_s3 hs_pos hs16 hp_pos hps10
      linarith
  · have htr := rate_le_two_s2_one_sub_p_proved G hσ P
    have : 4 * s ^ 3 ≤ 2 * p * s ^ 2 := by nlinarith [sq_pos_of_pos hs_pos]
    linarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
