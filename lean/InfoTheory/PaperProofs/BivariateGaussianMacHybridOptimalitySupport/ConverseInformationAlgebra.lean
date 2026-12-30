import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra

/-! Converting the two logarithmic information bounds to the scalar converse. -/

noncomputable section

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The logarithmic entropy bounds imply the multiplicative constraints used by
the converse minimization. -/
theorem distortion_ge_outerValue_of_log_bounds {n : ℕ} {ρ p H J dA dB D : ℝ}
    (hn : 0 < n) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p)
    (hH : 1 ≤ H) (hJ : 1 ≤ J) (hdA : 0 < dA) (hdB : 0 < dB) (hdBmax : dB ≤ b ρ)
    (hBudget : H + ρ * J ≤ C ρ p)
    (hTotal : (n : ℝ) / 2 * Real.log (a ρ / dA) + (n : ℝ) / 2 * Real.log (b ρ / dB)
      ≤ (n : ℝ) / 2 * Real.log H)
    (hDifference : (n : ℝ) / 2 * Real.log (b ρ / dB) ≤ (n : ℝ) / 2 * Real.log J)
    (hError : (dA + dB) / 2 ≤ D) : F ρ p (tStar ρ p) ≤ D := by
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hScale : 0 < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hn) (by norm_num)
  have hProd : (a ρ / dA) * (b ρ / dB) = a ρ * b ρ / (dA * dB) := by
    field_simp [hdA.ne', hdB.ne']
  rw [← mul_add, ← Real.log_mul (div_pos ha hdA).ne' (div_pos hb hdB).ne', hProd] at hTotal
  have hW := (le_of_mul_le_mul_left hTotal hScale)
  have hX := (le_of_mul_le_mul_left hDifference hScale)
  have hAB : a ρ * b ρ ≤ (dA * dB) * H := by
    have hDen := mul_pos hdA hdB
    have hRatio := (Real.log_le_log_iff (div_pos (mul_pos ha hb) hDen)
      (zero_lt_one.trans_le hH)).mp hW
    simpa only [mul_comm H] using (div_le_iff₀ hDen).mp hRatio
  have hB : b ρ ≤ dB * J := by
    have hRatio := (Real.log_le_log_iff (div_pos hb hdB) (zero_lt_one.trans_le hJ)).mp hX
    simpa only [mul_comm J] using (div_le_iff₀ hdB).mp hRatio
  exact distortion_ge_outerValue hρ hρ₁ hp hH hdB hdBmax hBudget hAB hB hError

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
