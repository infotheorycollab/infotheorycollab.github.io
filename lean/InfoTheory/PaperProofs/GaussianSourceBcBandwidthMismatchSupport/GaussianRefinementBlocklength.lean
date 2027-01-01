import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Choice of analog and digital block lengths for the expansion corner. -/

noncomputable section

open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Integer channel and source block lengths can approach every real
expanded bandwidth, while retaining the strict capacity margin for
the digital Wyner--Ziv bin index. -/
theorem exists_gaussianRefinement_blocklengths {b rateS rateC ε : ℝ}
    (hb : 1 < b) (hRateC : 0 < rateC) (hRate : rateS < (b - 1) * rateC)
    (hε : 0 < ε) (ks rs : ℕ) :
    ∃ k r : ℕ, ks ≤ k ∧ rs ≤ r ∧ 0 < k ∧ 0 < r ∧
      |((k + r : ℕ) : ℝ) / (k : ℝ) - b| < ε ∧
      (k : ℝ) * rateS < (r : ℝ) * rateC := by
  let α := b - 1
  let gap := α * rateC - rateS
  have hα : 0 < α := sub_pos.mpr hb
  have hg : 0 < gap := sub_pos.mpr hRate
  let K := max (max (ks : ℝ) (((rs : ℝ) + 1) / α)) (max (1 / ε) (rateC / gap))
  obtain ⟨k, hk⟩ := exists_nat_gt K
  let r := ⌊(k : ℝ) * α⌋₊
  have hK₁ : (ks : ℝ) < k := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hk
  have hK₂ : ((rs : ℝ) + 1) / α < k := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hk
  have hK₃ : 1 / ε < (k : ℝ) := (le_max_left _ _ |>.trans (le_max_right _ _)).trans_lt hk
  have hK₄ : rateC / gap < k := (le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hk
  have hk₀ : 0 < (k : ℝ) := (by positivity : 0 < 1 / ε).trans hK₃
  have hKr : (rs : ℝ) + 1 < (k : ℝ) * α := (div_lt_iff₀ hα).mp hK₂
  have hUp : (r : ℝ) ≤ (k : ℝ) * α := Nat.floor_le (mul_nonneg hk₀.le hα.le)
  have hDown : (k : ℝ) * α < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrs : 0 ≤ (rs : ℝ) := Nat.cast_nonneg rs
  have hr : (rs : ℝ) < (r : ℝ) := by linarith only [hKr, hDown]
  have hr₀ : 0 < (r : ℝ) := hrs.trans_lt hr
  refine ⟨k, r, Nat.cast_le.mp hK₁.le, Nat.cast_le.mp hr.le,
    Nat.cast_pos.mp hk₀, Nat.cast_pos.mp hr₀, ?_, ?_⟩
  · rw [Nat.cast_add, add_div, div_self hk₀.ne']
    have hUpper : 1 + (r : ℝ) / k ≤ b := by
      have h := (div_le_iff₀ hk₀).mpr (show (r : ℝ) ≤ α * k by simpa [mul_comm] using hUp)
      dsimp only [α] at h
      linarith
    have hLower : b - (1 + (r : ℝ) / k) < 1 / k := by
      refine (lt_div_iff₀ hk₀).mpr ?_
      dsimp only [α] at hDown
      have hs : (r : ℝ) / k * k = r := div_mul_cancel₀ _ hk₀.ne'
      nlinarith only [hDown, hs]
    rw [abs_of_nonpos (sub_nonpos.mpr hUpper), neg_sub]
    exact hLower.trans ((div_lt_iff₀ hk₀).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hK₃))
  · have hG : rateC < (k : ℝ) * gap := (div_lt_iff₀ hg).mp hK₄
    have hS := mul_lt_mul_of_pos_right hDown hRateC
    dsimp only [gap] at hG
    nlinarith only [hG, hS]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
