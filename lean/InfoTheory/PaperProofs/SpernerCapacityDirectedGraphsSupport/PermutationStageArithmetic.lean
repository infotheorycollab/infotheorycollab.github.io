import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageScales

/-! Exact comparisons for the parameters used by the degree-reduction algorithm. -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The floor defining the number of stage permutations can be found by
comparing a rational power when the balance bound is rational. -/
theorem le_coverStageLength_iff {p d : ℝ} (hp : 0 < p) (hp' : p < 1) (hd : 1 ≤ d) (j : ℕ) :
    j ≤ coverStageLength p d ↔ 1 ≤ d * p ^ (4 * j) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hLog : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp).mpr hp')
  rw [coverStageLength, Nat.le_floor_iff (div_nonneg (div_nonneg (Real.log_nonneg hd) hLog.le) (by norm_num)),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 4), le_div_iff₀ hLog,
    ← Real.log_nonneg_iff (mul_pos hd0 (pow_pos hp _)), Real.log_mul hd0.ne' (pow_pos hp _).ne',
    Real.log_pow, one_div, Real.log_inv, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> nlinarith only [h]

/-- The threshold used when scanning for a bad star. -/
def coverStageThreshold (p d : ℝ) : ℕ :=
  ⌈d * p ^ coverStageLength p d * (1 + 4 * d ^ (-(1 / 8 : ℝ)))⌉₊

/-- The stage threshold can be computed with two polynomial comparisons,
including the case of exact equality at an integer. -/
theorem coverStageThreshold_le_iff {p d : ℝ} (hp : 0 < p) (hd : 0 < d) (t : ℕ) :
    let μ := d * p ^ coverStageLength p d
    coverStageThreshold p d ≤ t ↔ μ ≤ (t : ℝ) ∧ (4 * μ) ^ 8 ≤ ((t : ℝ) - μ) ^ 8 * d := by
  intro μ
  let r := d ^ (1 / 8 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hμ : 0 < μ := mul_pos hd (pow_pos hp _)
  have hr8 : r ^ 8 = d := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  rw [coverStageThreshold, Nat.ceil_le, Real.rpow_neg hd.le]
  change μ * (1 + 4 * r⁻¹) ≤ (t : ℝ) ↔ μ ≤ (t : ℝ) ∧ (4 * μ) ^ 8 ≤ ((t : ℝ) - μ) ^ 8 * d
  rw [show μ * (1 + 4 * r⁻¹) = μ + (4 * μ) / r by rw [div_eq_mul_inv]; ring]
  constructor
  · intro h
    have ht : μ ≤ (t : ℝ) := (le_add_of_nonneg_right (by positivity : 0 ≤ (4 * μ) / r)).trans h
    refine ⟨ht, ?_⟩
    have hMul : 4 * μ ≤ ((t : ℝ) - μ) * r := (div_le_iff₀ hr).mp (by linarith only [h])
    simpa only [mul_pow, hr8] using pow_le_pow_left₀ (by positivity : 0 ≤ 4 * μ) hMul 8
  · rintro ⟨ht, hPow⟩
    rw [← hr8, ← mul_pow] at hPow
    have hMul := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4 * μ)
      (mul_nonneg (sub_nonneg.mpr ht) hr.le) (by decide : (8 : ℕ) ≠ 0)).mp hPow
    have hDiv := (div_le_iff₀ hr).mpr hMul
    linarith only [hDiv]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
