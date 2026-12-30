import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTournamentTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The large-length endpoint union costs a polynomial in the logarithmic scale. -/

noncomputable section

open Filter Asymptotics

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A common large-length pointwise tail is eventually below any prescribed negative
power of the scale `L`. The bounds on `s` and `z` are deliberately weaker than those
of the theorem's parameter choices. -/
theorem largeLength_tail_superpolynomial (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ s z : ℝ,
      L ^ (1 / 3 : ℝ) ≤ s → s ≤ L → L ^ (-(1 / 16 : ℝ)) ≤ z →
      3 / s ≤ Real.exp (-1) →
      let q := 3 / s
      2 * Real.exp (-(z ^ 2 / (3 * (q * (1 - Real.log q) ^ 2)))) ≤ 2 * L ^ (-A) := by
  have hLog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hScale := (tendsto_rpow_atTop (show (0 : ℝ) < 11 / 96 by norm_num)).eventually_ge_atTop
    (36 * (max 0 A + 1))
  filter_upwards [hLog, hScale, eventually_ge_atTop (3 : ℝ)] with L hlog hscale hL s z hs hsL hz hq
  intro q
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hnlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLogScale : Real.log L ≤ L ^ (1 / 32 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hnlog, abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using hlog
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hL0 _).trans_le hs
  have hz₀ : 0 < z := (Real.rpow_pos_of_pos hL0 _).trans_le hz
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hSlow : 1 ≤ s := (Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans hs
  have hG : |1 - Real.log q| ≤ 2 * L ^ (1 / 32 : ℝ) := by
    dsimp only [q]
    rw [Real.log_div (by norm_num) hs₀.ne']
    have hls := Real.log_le_log hs₀ hsL
    have hls₀ := Real.log_nonneg hSlow
    have hl3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hP : 1 ≤ L ^ (1 / 32 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]⟩
  have hD : 3 * (q * (1 - Real.log q) ^ 2) ≤ 36 * L ^ (1 / 16 : ℝ) / s := by
    have hP := pow_le_pow_left₀ (abs_nonneg _) hG 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (L ^ (1 / 32 : ℝ)) 2, ← Real.rpow_mul hL0.le,
      show (1 / 32 : ℝ) * ↑(2 : ℕ) = 1 / 16 by norm_num] at hP
    dsimp only [q]
    rw [show 36 * L ^ (1 / 16 : ℝ) / s = 3 * (3 / s * (4 * L ^ (1 / 16 : ℝ))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [q, show (2 : ℝ) ^ 2 = 4 by norm_num] using hP
  have hzSq : L ^ (-(1 / 8 : ℝ)) ≤ z ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hz 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      show (-(1 / 16 : ℝ)) * ↑(2 : ℕ) = -(1 / 8) by norm_num] at h
    exact h
  have hqLog : Real.log q ≤ -1 := by simpa using Real.log_le_log hq₀ hq
  have hdPos : 0 < 3 * (q * (1 - Real.log q) ^ 2) := by
    have hpos : 0 < 1 - Real.log q := by linarith
    positivity
  rw [Real.rpow_def_of_pos hL0]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [mul_neg, mul_comm (Real.log L) A]
  apply neg_le_neg
  by_cases hA : 0 ≤ A
  · rw [le_div_iff₀ hdPos]
    apply (mul_le_mul_of_nonneg_left hD (mul_nonneg hA hnlog)).trans
    have hScaleA : 36 * A ≤ L ^ (11 / 96 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) A) (by norm_num : (0 : ℝ) ≤ 36)]
    calc
      _ = (36 * A * Real.log L * L ^ (1 / 16 : ℝ)) / s := by ring
      _ ≤ (L ^ (11 / 96 : ℝ) * L ^ (1 / 32 : ℝ) * L ^ (1 / 16 : ℝ)) / s :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hScaleA hLogScale hnlog (by positivity)) (by positivity)) hs₀.le
      _ ≤ (L ^ (11 / 96 : ℝ) * L ^ (1 / 32 : ℝ) * L ^ (1 / 16 : ℝ)) / L ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _) hs
      _ = L ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_sub hL0]
        norm_num
      _ ≤ _ := hzSq
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) hnlog).trans (by positivity)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
