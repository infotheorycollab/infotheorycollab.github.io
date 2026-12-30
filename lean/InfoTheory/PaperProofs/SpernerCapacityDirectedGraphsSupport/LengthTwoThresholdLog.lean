import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoDisjointLog

/-! Explicit logarithmic error bounds around the length-two threshold. -/

noncomputable section

open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem scaled_log_gap_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ 2 * u) :
    |v * (Real.log u - Real.log v)| ≤ 2 * |u - v| := by
  by_cases huv : v ≤ u
  · have hlog := sub_nonneg.mpr (Real.log_le_log hv huv)
    have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h
    rw [abs_of_nonneg (mul_nonneg hv.le hlog), abs_of_nonneg (sub_nonneg.mpr huv)]
    calc
      _ ≤ v * (u / v - 1) := mul_le_mul_of_nonneg_left h hv.le
      _ = u - v := by field_simp
      _ ≤ _ := by linarith
  · have huv' := le_of_not_ge huv
    have hlog := sub_nonpos.mpr (Real.log_le_log hu huv')
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.le hlog),
      abs_of_nonpos (sub_nonpos.mpr huv')]
    calc
      _ = v * (Real.log v - Real.log u) := by ring
      _ ≤ v * (v / u - 1) := mul_le_mul_of_nonneg_left h hv.le
      _ = (v / u) * (v - u) := by field_simp
      _ ≤ 2 * (v - u) := by
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).2 hvu) (sub_nonneg.mpr huv')
      _ = _ := by ring

/-- The involution log mean has the printed threshold as center,
with a finite bound for the error throughout its scaling window. -/
theorem lengthTwoMu_log_center_bound {n m : ℕ} (hm : 2 ≤ m) (hmn : 2 * m ≤ n)
    (hscale : (m : ℝ) ≤ 8 * log2 (n : ℝ)) :
    |Real.log (lengthTwoMu n m) - Real.log 2 * ((m : ℝ) / 4 * (lengthTwoXn n - m))| ≤
      2 * (m : ℝ) ^ 2 / (n : ℝ) + Real.log (m : ℝ) + 2 +
        |4 * log2 (n : ℝ) - (m : ℝ)| + Real.log 2 / 4 := by
  have hn : 1 < n := by omega
  have hL : 0 < 4 * log2 (n : ℝ) := by
    exact mul_pos (by norm_num) (div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.log_pos (by norm_num)))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hgap := scaled_log_gap_le hL hm' (show (m : ℝ) ≤ 2 * (4 * log2 (n : ℝ)) by linarith)
  have hhalf : |(m : ℝ) / 2 * (Real.log (4 * log2 (n : ℝ)) - Real.log m)| ≤
      |4 * log2 (n : ℝ) - (m : ℝ)| := by
    rw [show (m : ℝ) / 2 * (Real.log (4 * log2 (n : ℝ)) - Real.log m) =
      ((m : ℝ) * (Real.log (4 * log2 (n : ℝ)) - Real.log m)) / 2 by ring,
      abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith only [hgap]
  have h := lengthTwoMu_log_symmetric hm hmn
  dsimp only at h
  rw [lengthTwoMu_log_threshold_identity hn (m : ℝ)] at h
  have hc : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨hhalfL, hhalfU⟩ := abs_le.mp hhalf
  apply abs_le.mpr
  constructor <;> linarith only [h.1, h.2, hhalfL, hhalfU, hc]

/-- The same finite estimate for the log mean of disjoint-projection codes,
with the one-unit shift of the printed center. -/
theorem lengthTwoNu_log_center_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : 4 * m ≤ n)
    (hscale : (m : ℝ) ≤ 8 * log2 (n : ℝ)) :
    |Real.log (lengthTwoNu n m) - Real.log 2 * ((m : ℝ) / 2 * (lengthTwoXn n - 1 - m))| ≤
      8 * (m : ℝ) ^ 2 / (n : ℝ) + Real.log (m : ℝ) + 1 +
        2 * |4 * log2 (n : ℝ) - (m : ℝ)| := by
  have hn : 1 < n := by omega
  have hL : 0 < 4 * log2 (n : ℝ) := by
    exact mul_pos (by norm_num) (div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.log_pos (by norm_num)))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogm := Real.log_nonneg (show 1 ≤ (m : ℝ) by exact_mod_cast hm)
  have hrem : 0 ≤ 8 * (m : ℝ) ^ 2 / (n : ℝ) := by positivity
  have hgap := scaled_log_gap_le hL hm' (show (m : ℝ) ≤ 2 * (4 * log2 (n : ℝ)) by linarith)
  have h := lengthTwoNu_log_bounds hm hmn
  dsimp only at h
  rw [lengthTwoNu_log_threshold_identity hn (m : ℝ)] at h
  obtain ⟨hgapL, hgapU⟩ := abs_le.mp hgap
  apply abs_le.mpr
  constructor <;> linarith only [h.1, h.2, hgapL, hgapU, hlogm, hrem]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
