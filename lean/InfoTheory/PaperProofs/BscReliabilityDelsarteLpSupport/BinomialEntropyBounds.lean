import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.KrawtchoukBound

/-! # Binary entropy bounds for binomial coefficients -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

theorem log2_choose_upper {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    log2 (n.choose k : ℝ) ≤ (n : ℝ) * h2 ((k : ℝ) / (n : ℝ)) := by
  have hk0 : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h := Real.log_le_log hk0 (CompoundBscZReliability.choose_le_exp_entropy hn hk)
  rw [Real.log_exp] at h
  simpa only [log2, h2, CompoundBscZReliability.h, mul_div_assoc] using
    div_le_div_of_nonneg_right h log2_pos_log2.le

theorem log2_choose_lower {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n : ℝ) * h2 ((k : ℝ) / (n : ℝ)) - log2 ((n : ℝ) + 1) ≤ log2 (n.choose k : ℝ) := by
  have h := log2_le_log2 (by positivity) (CompoundBscZReliability.exp_entropy_div_le_choose hn hk)
  rw [log2_div (Real.exp_pos _).ne' (by positivity)] at h
  unfold log2 at h
  rw [Real.log_exp] at h
  simpa only [log2, h2, CompoundBscZReliability.h, mul_div_assoc] using h

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
