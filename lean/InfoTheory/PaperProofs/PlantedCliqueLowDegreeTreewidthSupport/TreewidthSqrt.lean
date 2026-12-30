import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthLower

/-! Corollary at the `√n` scale: if `k ≤ λ √n` and `8 (t+1) 2^t λ² ≤ 1`, then
`R(T_t) ≤ S(T_t) ≤ 8 (4 (t+1) 2^t λ²)²`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

variable {n : ℕ}

/-- **Corollary (square-root scale).** Given the cited labelled-treewidth count bound, if
`k² ≤ lam² n` and `4 (t+1) 2^t lam² ≤ 1/2`, then `R(T_t) ≤ S(T_t) ≤ 8 (4 (t+1) 2^t lam²)²`. -/
theorem tw_sqrt_scale (hB : BasteNoySauBound) {k : ℕ} (hk : k ≤ n) (hn : 0 < n) (t : ℕ)
    {lam : ℝ} (hkl : (k:ℝ) ^ 2 ≤ lam ^ 2 * n) (hlam : 4 * (t + 1) * 2 ^ t * lam ^ 2 ≤ 1 / 2) :
    subspaceRatio (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n t) ≤
        chiSubspace (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n t) ∧
      chiSubspace (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n t) ≤
        8 * (4 * (t + 1) * 2 ^ t * lam ^ 2) ^ 2 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) ≤ 4 * (t + 1) * 2 ^ t := by positivity
  have hkn : (k:ℝ) ^ 2 / n ≤ lam ^ 2 := by rw [div_le_iff₀ hnR]; exact hkl
  have hr : 4 * (t + 1) * 2 ^ t * (k:ℝ) ^ 2 / n ≤ 4 * (t + 1) * 2 ^ t * lam ^ 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hkn hc
  obtain ⟨h1, h2⟩ := tw_lower_finite hB hk hn t (hr.trans hlam)
  refine ⟨h1, h2.trans ?_⟩
  have h0 : (0:ℝ) ≤ 4 * (t + 1) * 2 ^ t * (k:ℝ) ^ 2 / n := by positivity
  have := pow_le_pow_left₀ h0 hr 2
  linarith

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
