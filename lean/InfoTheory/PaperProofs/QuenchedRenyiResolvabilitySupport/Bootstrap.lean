import Mathlib

/-!
# The self-bounding (bootstrap) step of the upper bound
-/

open Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

/-- `v^{α/2} ≤ v + b` whenever `v^{α-1} ≤ b`, `α ≥ 2`. -/
theorem half_pow_le {α v b : ℝ} (hα : 2 ≤ α) (hv : 0 ≤ v) (hvb : v ^ (α - 1) ≤ b) :
    v ^ (α / 2) ≤ v + b := by
  have hb : 0 ≤ b := le_trans (rpow_nonneg hv _) hvb
  rcases le_or_gt v 1 with h | h
  · have : v ^ (α / 2) ≤ v := rpow_le_self_of_le_one hv h (by linarith)
    linarith
  · have : v ^ (α / 2) ≤ v ^ (α - 1) :=
      rpow_le_rpow_of_exponent_le h.le (by linarith)
    linarith

/-- The bootstrap: eliminate `z` from `z - μ^α ≤ C (v z^{1-2/α} + b)`. -/
theorem bootstrap {α C z μ v b : ℝ} (hα : 2 < α) (hC : 1 ≤ C) (hz : 0 ≤ z)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hv : 0 ≤ v) (hvb : v ^ (α - 1) ≤ b)
    (h : z - μ ^ α ≤ C * (v * z ^ (1 - 2 / α) + b)) :
    z - μ ^ α ≤ (4 * C) ^ (α / 2) * (v + b) := by
  have hb : 0 ≤ b := le_trans (rpow_nonneg hv _) hvb
  have hα0 : 0 < α := by linarith
  have hθ0 : 0 ≤ 1 - 2 / α := by
    have : 2 / α < 1 := by rw [div_lt_one hα0]; linarith
    linarith
  have hθ1 : 1 - 2 / α ≤ 1 := by
    have : 0 ≤ 2 / α := by positivity
    linarith
  have hK : 4 * C ≤ (4 * C) ^ (α / 2) := self_le_rpow_of_one_le (by linarith) (by linarith)
  have hvb' := half_pow_le hα.le hv hvb
  have hμα : 0 ≤ μ ^ α := rpow_nonneg hμ0 α
  have hμ1' : μ ^ α ≤ 1 := rpow_le_one hμ0 hμ1 hα0.le
  have hsum : 0 ≤ v + b := add_nonneg hv hb
  rcases le_or_gt z 2 with hz2 | hz2
  · have h1 : z ^ (1 - 2 / α) ≤ 2 := by
      calc z ^ (1 - 2 / α) ≤ (2:ℝ) ^ (1 - 2 / α) := rpow_le_rpow hz hz2 hθ0
        _ ≤ (2:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 2 := rpow_one 2
    have h2 : v * z ^ (1 - 2 / α) ≤ 2 * v := by nlinarith
    calc z - μ ^ α ≤ C * (2 * v + b) := by nlinarith
      _ ≤ 4 * C * (v + b) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hsum
  · have hzpos : 0 < z := by linarith
    have hzθ : 0 < z ^ (1 - 2 / α) := rpow_pos_of_pos hzpos _
    rcases le_or_gt (v * z ^ (1 - 2 / α)) b with hvz | hvz
    · have : z ≤ 4 * C * b := by nlinarith
      calc z - μ ^ α ≤ z := by linarith
        _ ≤ 4 * C * b := this
        _ ≤ (4 * C) ^ (α / 2) * b := mul_le_mul_of_nonneg_right hK hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · -- z < 4 C v z^θ, hence z^{2/α} < 4 C v
      have hlt : z < 4 * C * v * z ^ (1 - 2 / α) := by nlinarith
      have hsplit : z = z ^ (1 - 2 / α) * z ^ (2 / α) := by
        rw [← rpow_add hzpos]; ring_nf; rw [rpow_one]
      have h2 : z ^ (2 / α) < 4 * C * v := by
        have : z ^ (1 - 2 / α) * z ^ (2 / α) < z ^ (1 - 2 / α) * (4 * C * v) := by
          rw [← hsplit]; linarith
        exact lt_of_mul_lt_mul_left this hzθ.le
      have h3 : z < (4 * C * v) ^ (α / 2) := by
        have := rpow_lt_rpow (rpow_nonneg hzpos.le (2 / α)) h2 (by positivity : 0 < α / 2)
        rwa [← rpow_mul hzpos.le, show 2 / α * (α / 2) = 1 by field_simp, rpow_one] at this
      rw [mul_rpow (by linarith) hv] at h3
      calc z - μ ^ α ≤ z := by linarith
        _ ≤ (4 * C) ^ (α / 2) * v ^ (α / 2) := h3.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hvb' (by positivity)

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
