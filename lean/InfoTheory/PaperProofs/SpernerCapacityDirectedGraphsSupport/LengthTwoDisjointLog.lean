import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCountLogBounds

/-! Quantitative logarithmic estimates for the disjoint-projection contribution. -/

noncomputable section

open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The disjoint-projection mean in the length-two concentration proof. -/
def lengthTwoNu (n m : ℕ) : ℝ :=
  (n.descFactorial (2 * m) : ℝ) / (m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2)

/-- Falling-factorial and factorial errors in the disjoint-projection mean. -/
theorem lengthTwoNu_log_bounds {n m : ℕ} (hm : 1 ≤ m) (hmn : 4 * m ≤ n) :
    let v := (m : ℝ)
    let lead := 2 * v * Real.log n - v * Real.log v + v - v * (v - 1) / 2 * Real.log 2
    lead - (8 * v ^ 2 / (n : ℝ) + Real.log v + 1) ≤ Real.log (lengthTwoNu n m) ∧
      Real.log (lengthTwoNu n m) ≤ lead := by
  dsimp only
  have hfall := log_descFactorial_error (n := n) (m := 2 * m) (by omega) (by omega)
  have hfact := log_factorial_linear_error hm
  have hfallPos : 0 < (n.descFactorial (2 * m) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show 2 * m ≤ n by omega))
  have hfactPos : 0 < (m.factorial : ℝ) := by positivity
  have hchoose : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self m).two_dvd]
    simp only [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat]
  unfold lengthTwoNu
  rw [Real.log_div (div_pos hfallPos hfactPos).ne' (by positivity),
    Real.log_div hfallPos.ne' hfactPos.ne', Real.log_pow, hchoose]
  push_cast at hfall
  have herror : 2 * (2 * (m : ℝ)) ^ 2 / (n : ℝ) = 8 * (m : ℝ) ^ 2 / (n : ℝ) := by ring
  rw [herror] at hfall
  exact ⟨by linarith only [hfall.2, hfact.2], by linarith only [hfall.1, hfact.1]⟩

/-- Algebraic correspondence between the last estimate and the printed cutoff translation. -/
theorem lengthTwoNu_log_threshold_identity {n : ℕ} (hn : 1 < n) (v : ℝ) :
    2 * v * Real.log n - v * Real.log v + v - v * (v - 1) / 2 * Real.log 2 =
      Real.log 2 * (v / 2 * (lengthTwoXn n - 1 - v)) +
      v * (Real.log (4 * log2 (n : ℝ)) - Real.log v) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL : 0 < log2 (n : ℝ) := div_pos (Real.log_pos hn') hc
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] <;> norm_num
  have hconst : Real.log (4 / Real.exp 1) = 2 * Real.log 2 - 1 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', hlog4, Real.log_exp]
  rw [Real.log_mul (by norm_num) hL.ne', hlog4]
  unfold lengthTwoXn log2
  rw [hconst]
  field_simp [hc.ne'] <;> ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
