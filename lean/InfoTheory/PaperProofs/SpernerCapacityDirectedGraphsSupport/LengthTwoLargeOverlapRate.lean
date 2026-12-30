import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCenteredOrders

/-! Uniform exponent savings when the candidates overlap substantially. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem eventually_lengthTwo_highOverlap_savings {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ b d : ℕ, d ≤ b → b ≤ m n → (9 / 10 : ℝ) * (m n : ℝ) < (d : ℝ) →
      let L := log2 (n : ℝ)
      let t := (m n : ℝ) - d
      let h := (b : ℝ) - d
      ((9 / 10 : ℝ) * (2 * t - h) * L - 1 ≤
        (lengthTwoR (m n) : ℝ) - ((lengthTwoR b : ℝ) + lengthTwoR d) / 2) ∧
      (((9 / 5 : ℝ) * t - (7 / 5 : ℝ) * h) * L - 1 ≤
        (lengthTwoI (m n) : ℝ) - (lengthTwoI d : ℝ) - ((b.choose 2 : ℝ) - (d.choose 2 : ℝ)) / 3) := by
  have hL := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hRatio := lengthTwoCenteredOrder_tendsto hm
  filter_upwards [hL.eventually_ge_atTop 100,
    hRatio.eventually (eventually_gt_nhds (by norm_num : (399 / 100 : ℝ) < 4)),
    hRatio.eventually_lt_const (by norm_num : (4 : ℝ) < 401 / 100)]
    with n hL100 hMlow hMhigh b d hdb hbm hd
  intro L t h
  change (100 : ℝ) ≤ L at hL100
  have hL0 : 0 < L := by linarith only [hL100]
  have hLow : (399 / 100 : ℝ) * L < (m n : ℝ) := (lt_div_iff₀ hL0).mp hMlow
  have hHigh : (m n : ℝ) < (401 / 100 : ℝ) * L := (div_lt_iff₀ hL0).mp hMhigh
  have hdb' : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hbm' : (b : ℝ) ≤ m n := by exact_mod_cast hbm
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hdb', hbm']
  have hh : 0 ≤ h := by dsimp [h]; exact sub_nonneg.mpr hdb'
  have hth : 0 ≤ t - h := by dsimp [t, h]; linarith only [hbm']
  have hd1 : 1 ≤ d := by
    have hd' : (1 : ℝ) ≤ d := by linarith only [hd, hLow, hL100]
    exact_mod_cast hd'
  have hF : (9 / 10 : ℝ) * L ≤ ((m n : ℝ) + b - 2) / 8 := by linarith only [hLow, hd, hdb', hL100]
  have hG : (9 / 10 : ℝ) * L ≤ ((m n : ℝ) + d - 2) / 8 := by linarith only [hLow, hd, hL100]
  have hI : (9 / 5 : ℝ) * L ≤ ((m n : ℝ) + d) / 4 := by linarith only [hLow, hd, hL100]
  have hJ : ((b : ℝ) + d - 1) / 6 ≤ (7 / 5 : ℝ) * L := by linarith only [hHigh, hdb', hbm', hL100]
  constructor
  · have hSave := involution_pair_saving hd1 hdb hbm
    change ((m n : ℝ) + b - 2) / 8 * (t - h) + ((m n : ℝ) + d - 2) / 8 * t - 1 ≤ _ at hSave
    nlinarith only [hSave, mul_le_mul_of_nonneg_right hF hth, mul_le_mul_of_nonneg_right hG ht]
  · have hSave := non_involutive_cycle_reduction hdb hbm
    change ((m n : ℝ) + d) / 4 * t - ((b : ℝ) + d - 1) / 6 * h - 1 ≤ _ at hSave
    nlinarith only [hSave, mul_le_mul_of_nonneg_right hI ht, mul_le_mul_of_nonneg_right hJ hh]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
