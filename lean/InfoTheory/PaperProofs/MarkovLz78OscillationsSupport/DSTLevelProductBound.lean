import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathCutoffs

/-! The product bound stays finite at the negative tilt used to control
weighted sums of exponential atoms. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Consecutive tilted inverse products are bounded independently of the
number of factors whenever the initial exponent is above one. -/
theorem dstLevelInverseProduct_norm_le {s : ℕ} (M : PosMarkov s) {shift : ℝ}
    (hShift : -1 < shift) (start count : ℕ) :
    M.matInfNorm (dstLevelInverseProduct M (dstConsecutiveLevels shift start count)) ≤
      Real.exp (M.pMax ^ (1 + shift) * M.pMax ^ start /
        ((1 - M.pMax ^ (1 + shift)) * (1 - M.pMax))) := by
  let r := M.pMax ^ (1 + shift)
  have hr : 0 < r := Real.rpow_pos_of_pos M.pMax_pos _
  have hr1 : r < 1 := Real.rpow_lt_one M.pMax_pos.le M.pMax_lt_one (by linarith)
  have hPr : 0 < 1 - r := sub_pos.mpr hr1
  have hPp : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
  let bound (k : ℕ) : ℝ := r * M.pMax ^ k / ((1 - r) * (1 - M.pMax))
  have hBound_nonneg (k : ℕ) : 0 ≤ bound k := by
    exact div_nonneg (mul_nonneg hr.le (pow_nonneg M.pMax_pos.le _)) (mul_pos hPr hPp).le
  have hStep (k : ℕ) : M.matInfNorm (PosMarkov.neumannInv
      (tiltedEdgeMat M ((k : ℝ) + 2 + shift))) ≤ Real.exp (r * M.pMax ^ k / (1 - r)) := by
    let A := tiltedEdgeMat M ((k : ℝ) + 2 + shift)
    let q := r * M.pMax ^ k
    have hq₀ : 0 ≤ q := mul_nonneg hr.le (pow_nonneg M.pMax_pos.le _)
    have hq : q ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ M.pMax_pos.le M.pMax_lt_one.le)
    have hNorm : M.matInfNorm A ≤ q := by
      have h := tiltedEdgeMat_norm_le M (a := (k : ℝ) + 2 + shift)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [show (k : ℝ) + 2 + shift - 1 = (1 + shift) + (k : ℝ) by ring,
        Real.rpow_add M.pMax_pos, Real.rpow_natCast] at h
      exact h
    have hNorm₁ : M.matInfNorm A < 1 := (hNorm.trans hq).trans_lt hr1
    have hDen : 0 < 1 - M.matInfNorm A := sub_pos.mpr hNorm₁
    have hDen_le : 1 - r ≤ 1 - M.matInfNorm A := sub_le_sub_left (hNorm.trans hq) _
    calc
      _ ≤ 1 / (1 - M.matInfNorm A) := M.matInfNorm_neumannInv_le hNorm₁
      _ = 1 + M.matInfNorm A / (1 - M.matInfNorm A) := by field_simp [hDen.ne'] <;> ring
      _ ≤ 1 + q / (1 - r) := add_le_add le_rfl
        ((div_le_div_of_nonneg_right hNorm hDen.le).trans (div_le_div_of_nonneg_left hq₀ hPr hDen_le))
      _ ≤ Real.exp (q / (1 - r)) := by simpa only [add_comm] using Real.add_one_le_exp (q / (1 - r))
  have hSplit (k : ℕ) : r * M.pMax ^ k / (1 - r) + bound (k + 1) = bound k := by
    dsimp only [bound]
    rw [pow_succ]
    field_simp [hPr.ne', hPp.ne'] <;> ring
  change M.matInfNorm (dstLevelInverseProduct M (dstConsecutiveLevels shift start count)) ≤
    Real.exp (bound start)
  induction count generalizing start with
  | zero =>
    simpa only [dstConsecutiveLevels, dstLevelInverseProduct, List.map_nil, List.prod_nil,
      M.matInfNorm_one] using Real.one_le_exp (hBound_nonneg start)
  | succ n ih =>
    rw [dstConsecutiveLevels, dstLevelInverseProduct, List.map_cons, List.prod_cons]
    calc
      _ ≤ M.matInfNorm (PosMarkov.neumannInv (tiltedEdgeMat M ((start : ℝ) + 2 + shift))) *
          M.matInfNorm (dstLevelInverseProduct M (dstConsecutiveLevels shift (start + 1) n)) :=
        M.matInfNorm_mul_le _ _
      _ ≤ Real.exp (r * M.pMax ^ start / (1 - r)) * Real.exp (bound (start + 1)) :=
        mul_le_mul (hStep start) (ih (start + 1)) (M.matInfNorm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, hSplit]

/-- An explicit common entry bound for all cutoff products. -/
theorem dstLevelInverseProduct_entry_le {s : ℕ} (M : PosMarkov s) {shift : ℝ}
    (hShift : -1 < shift) (i j : Fin s) (n : ℕ) :
    dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n) i j ≤
      Real.exp (M.pMax ^ (1 + shift) / ((1 - M.pMax ^ (1 + shift)) * (1 - M.pMax))) := by
  trans M.matInfNorm (dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n))
  · exact (le_abs_self _).trans (M.abs_entry_le_matInfNorm _ _ _)
  · simpa only [pow_zero, mul_one] using dstLevelInverseProduct_norm_le M hShift 0 n

end InfoTheory.PaperProofs.MarkovLz78Oscillations
