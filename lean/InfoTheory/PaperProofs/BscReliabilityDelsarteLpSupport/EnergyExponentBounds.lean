import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyPuncturing
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RateRounding

/-! # Uniform bounds for the finite normalized optimal energy -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

theorem normalized_SzStar_bounds {z R : ℝ} {n : ℕ}
    (hz : 0 < z) (hz₁ : z ≤ 1) (hR : 0 < R) (hn : 0 < n) :
    -(R + 1) ≤ -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ∧
      -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ≤ bParam z + R + 1 := by
  have hM := Mn_ge_two hn hR
  have hM' : (0 : ℝ) < Mn n R := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLow := SzStar_lower (n := n) hz hz₁ hM
  have hS := lt_of_lt_of_le (div_pos (pow_pos hz _) hM') hLow
  have hLogUp := (log2_le_log2 hS (SzStar_upper hz.le hz₁ (by omega))).trans (log2_Mn_bounds n hR.le).2
  have hLogLow := log2_le_log2 (div_pos (pow_pos hz n) hM') hLow
  rw [log2_div (pow_pos hz n).ne' hM'.ne', log2_pow] at hLogLow
  have hRUp := (log2_Mn_bounds n hR.le).2
  rw [show -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) =
    -log2 (SzStar z n (Mn n R)) / (n : ℝ) by ring]
  constructor
  · apply (le_div_iff₀ hn').mpr
    nlinarith only [hn₁, hLogUp]
  · apply (div_le_iff₀ hn').mpr
    unfold bParam
    nlinarith only [hn₁, hLogLow, hRUp]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
