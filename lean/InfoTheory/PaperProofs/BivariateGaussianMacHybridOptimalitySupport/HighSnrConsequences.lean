import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnr
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel
import Mathlib.Analysis.Asymptotics.Basic

/-! Transfer the benchmark and asymptotic formula to the operational optimum. -/

noncomputable section

open Filter

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The exact benchmark lies in the interval identified by the printed digits. -/
theorem benchmark_printed_digits :
    (0.2207764739313680 : ℝ) ≤ 1 / Real.sqrt 22 + 1 / 132 ∧
      1 / Real.sqrt 22 + 1 / 132 < (0.2207764739313681 : ℝ) := by
  let x := 1 / Real.sqrt 22
  have hx : 0 < x := by dsimp [x]; positivity
  have hSq : x ^ 2 = 1 / 22 := by
    dsimp only [x]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
  have hLower :
      ((0.2207764739313680 : ℝ) - 1 / 132) ^ 2 ≤ x ^ 2 := by rw [hSq]; norm_num
  have hUpper :
      x ^ 2 < ((0.2207764739313681 : ℝ) - 1 / 132) ^ 2 := by rw [hSq]; norm_num
  have hlo : (0.2207764739313680 : ℝ) - 1 / 132 ≤ x :=
    (pow_le_pow_iff_left₀ (by norm_num) hx.le (by decide : (2 : ℕ) ≠ 0)).mp hLower
  have hhi : x < (0.2207764739313681 : ℝ) - 1 / 132 :=
    (pow_lt_pow_iff_left₀ hx.le (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp hUpper
  change (0.2207764739313680 : ℝ) ≤ x + 1 / 132 ∧
    x + 1 / 132 < (0.2207764739313681 : ℝ)
  constructor <;> linarith

theorem mac_highSnr_consequences
    (hExact : ∀ {ρ p : ℝ}, 0 < ρ → ρ < 1 → hybridThreshold ρ ≤ p →
      macOptimalDistortion ρ p = Φ ρ p) :
    macOptimalDistortion (1 / 2) 5 = 1 / Real.sqrt 22 + 1 / 132 ∧
    ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (∀ {p : ℝ}, hybridThreshold ρ ≤ p →
        macOptimalDistortion ρ p =
          Real.sqrt ((1 - ρ) / (2 * p)) / Real.sqrt (1 + 1 / (2 * p)) +
            ρ * (1 - ρ) / (2 * (1 + ρ) * (1 + 2 * p))) ∧
      (fun p : ℝ => macOptimalDistortion ρ p -
        (leadingCoefficient ρ / Real.sqrt p + secondCoefficient ρ / p))
        =O[atTop] (fun p : ℝ => p ^ (-(3 / 2) : ℝ)) := by
  have hBench : hybridThreshold (1 / 2) ≤ 5 := by
    norm_num [hybridThreshold, a, b]
  refine ⟨(hExact (by norm_num) (by norm_num) hBench).trans benchmark_value, ?_⟩
  intro ρ hρ hρ₁
  refine ⟨?_, ?_⟩
  · intro p hp
    have hPositive : 0 < p := (hybridThreshold_pos hρ hρ₁).trans_le hp
    have hRatio : (1 - ρ) / (1 + 2 * p) = ((1 - ρ) / (2 * p)) / (1 + 1 / (2 * p)) := by
      field_simp [hPositive.ne', show 1 + 2 * p ≠ 0 by positivity] <;> ring
    rw [hExact hρ hρ₁ hp, Φ, hRatio, Real.sqrt_div (div_nonneg (sub_nonneg.mpr hρ₁.le) (by positivity))]
  · apply (highSNR_expansion hρ hρ₁).congr' _ (Filter.EventuallyEq.rfl)
    filter_upwards [eventually_ge_atTop (hybridThreshold ρ)] with p hp
    rw [hExact hρ hρ₁ hp]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
