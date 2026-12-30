import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageScales

/-! The uniform exponential tail needed for a covering stage. -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- At the star-exposure scale the factorial-moment bound is at most
`exp(-sqrt(d)/2)`. -/
theorem coverStage_star_exp_bound {d e mu q base : ℝ} {j k : ℕ}
    (hd : 0 < d) (he : e = d ^ (-(1 / 8 : ℝ))) (he' : e ≤ 1 / 3) (hMu : 0 < mu)
    (hq : 0 ≤ q) (hj : d ^ (5 / 8 : ℝ) / 2 ≤ (j : ℝ))
    (hNum : d * q ^ k ≤ mu * (1 + e)) (hBase : mu * (1 + 3 * e) ≤ base) :
    (d / base) ^ j * q ^ (k * j) ≤ Real.exp (-(Real.sqrt d / 2)) := by
  have he0 : 0 < e := he.symm ▸ Real.rpow_pos_of_pos hd _
  have hb : 0 < base := (mul_pos hMu (by positivity)).trans_le hBase
  have hRatio : d * q ^ k / base ≤ (1 + e) / (1 + 3 * e) := by
    calc
      _ ≤ (mu * (1 + e)) / (mu * (1 + 3 * e)) :=
        div_le_div₀ (by positivity) hNum (by positivity) hBase
      _ = _ := mul_div_mul_left _ _ hMu.ne'
  have hLinear : (1 + e) / (1 + 3 * e) ≤ 1 - e := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + 3 * e)).mpr
    nlinarith only [mul_nonneg he0.le (show 0 ≤ 1 - 3 * e by linarith)]
  have hExp : 1 - e ≤ Real.exp (-e) := by
    linarith only [Real.add_one_le_exp (-e)]
  have hScale : Real.sqrt d / 2 ≤ (j : ℝ) * e := by
    have hPow : d ^ (5 / 8 : ℝ) * e = Real.sqrt d := by
      rw [he, ← Real.rpow_add hd, Real.sqrt_eq_rpow]
      norm_num
    calc
      _ = (d ^ (5 / 8 : ℝ) / 2) * e := by rw [div_mul_eq_mul_div, hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hj he0.le
  calc
    _ = (d * q ^ k / base) ^ j := by rw [pow_mul, ← mul_pow, div_mul_eq_mul_div]
    _ ≤ Real.exp (-e) ^ j :=
      pow_le_pow_left₀ (by positivity) (hRatio.trans (hLinear.trans hExp)) _
    _ = Real.exp (-(j : ℝ) * e) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
