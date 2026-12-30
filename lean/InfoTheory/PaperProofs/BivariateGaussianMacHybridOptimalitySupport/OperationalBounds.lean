import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel

/-! Passing finite-block distortion guarantees to the operational infimum. -/

noncomputable section

open Filter
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem le_macOptimalDistortion_of_block_bound {ρ p B : ℝ}
    (hne : ∃ D, MacDistortionsAchievable ρ p (fun _ => D))
    (hBound : ∀ {n : ℕ}, 0 < n → ∀ code : GaussianMacCode n,
      (∀ i, code.power ρ i ≤ ENNReal.ofReal p) →
        ENNReal.ofReal B ≤ max (code.distortion ρ 0) (code.distortion ρ 1)) :
    B ≤ macOptimalDistortion ρ p := by
  unfold macOptimalDistortion
  refine le_csInf (s := {D | MacDistortionsAchievable ρ p (fun _ => D)}) hne ?_
  intro D hD
  change MacDistortionsAchievable ρ p (fun _ => D) at hD
  obtain ⟨hNonneg, code, hPower, hDistortion⟩ := hD
  by_contra hlt
  have hDB : D < B := lt_of_not_ge hlt
  let ε := (B - D) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hAtTop : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (code n).distortion ρ 0 ≤ ENNReal.ofReal (D + ε) ∧
      (code n).distortion ρ 1 ≤ ENNReal.ofReal (D + ε) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hDistortion 0 ε hε,
      hDistortion 1 ε hε] with n hn hFirst hSecond
    exact ⟨hn, hFirst, hSecond⟩
  obtain ⟨n, hn, hFirst, hSecond⟩ := hAtTop.exists
  have h := (hBound hn (code n) (hPower n hn)).trans (max_le hFirst hSecond)
  have hErr : 0 ≤ D + ε := add_nonneg (hNonneg 0) hε.le
  have hReal := (ENNReal.ofReal_le_ofReal_iff hErr).mp h
  dsimp [ε] at hReal
  linarith

theorem macOptimalDistortion_antitone_power {ρ p q : ℝ} (hpq : p ≤ q)
    (hne : ∃ D, MacDistortionsAchievable ρ p (fun _ => D)) :
    macOptimalDistortion ρ q ≤ macOptimalDistortion ρ p := by
  unfold macOptimalDistortion
  refine le_csInf (s := {D | MacDistortionsAchievable ρ p (fun _ => D)}) hne ?_
  intro D hD
  change macOptimalDistortion ρ q ≤ D
  exact macOptimalDistortion_le (macDistortionsAchievable_mono_power hD hpq)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
