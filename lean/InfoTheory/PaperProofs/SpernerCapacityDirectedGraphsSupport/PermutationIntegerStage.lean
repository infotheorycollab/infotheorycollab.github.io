import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRationalStage
import Mathlib.Data.Nat.Size

/-! Evaluate the stage tests with bounded-size integers. -/

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem rationalStageLength_test_integer (a b d j : ℕ) (hb : 0 < b) :
    (1 : ℚ) ≤ (d : ℚ) * ((a : ℚ) / (b : ℚ)) ^ (4 * j) ↔ b ^ (4 * j) ≤ d * a ^ (4 * j) := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  norm_cast

theorem rationalStageThreshold_test_integer (a b d k t : ℕ) (hb : 0 < b) :
    let μ := (d : ℚ) * ((a : ℚ) / (b : ℚ)) ^ k
    let u := d * a ^ k
    let v := b ^ k
    (μ ≤ (t : ℚ) ∧ (4 * μ) ^ 8 ≤ ((t : ℚ) - μ) ^ 8 * (d : ℚ)) ↔
      u ≤ t * v ∧ (4 * u) ^ 8 ≤ (t * v - u) ^ 8 * d := by
  intro μ u v
  have hv : 0 < (v : ℚ) := by dsimp [v]; positivity
  have hm : μ = (u : ℚ) / (v : ℚ) := by
    dsimp [μ, u, v]
    simp only [Nat.cast_mul, Nat.cast_pow, div_pow, mul_div_assoc]
  have he : μ ≤ (t : ℚ) ↔ u ≤ t * v := by
    rw [hm, div_le_iff₀ hv]
    norm_cast
  rw [he]
  refine and_congr_right fun h => ?_
  have hl : 4 * μ = ((4 * u : ℕ) : ℚ) / (v : ℚ) := by
    simp only [hm, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  have hr : (t : ℚ) - μ = ((t * v - u : ℕ) : ℚ) / (v : ℚ) := by
    rw [hm, Nat.cast_sub h, sub_div]
    simp only [Nat.cast_mul, mul_div_cancel_right₀ _ hv.ne']
  rw [hl, hr, div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  norm_cast

/-- Each power used during either bounded search has polynomial bit length. -/
theorem stage_integer_power_size_le {n a k : ℕ} (ha : a ≤ 2 * n) (hk : k ≤ 144 * n) :
    (a ^ k).size ≤ (n + 1) * (144 * n) + 1 := by
  have hn : n ≤ 2 ^ n := n.lt_two_pow_self.le
  have hA : a ≤ 2 ^ (n + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact ha.trans (Nat.mul_le_mul_left 2 hn)
  have hPow : a ^ k ≤ 2 ^ ((n + 1) * (144 * n)) := by
    calc
      _ ≤ (2 ^ (n + 1) : ℕ) ^ k := Nat.pow_le_pow_left hA _
      _ = 2 ^ ((n + 1) * k) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)
  exact (Nat.size_le_size hPow).trans_eq Nat.size_pow

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
