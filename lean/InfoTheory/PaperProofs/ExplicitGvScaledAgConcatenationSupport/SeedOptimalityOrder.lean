import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateJoint
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateSeedCoefficient
import Lean.Util.CollectAxioms

/-! The lower-tail construction reaches the order scale used in the Rao converse. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The unrounded lower-tail order per binary coordinate, normalized by the
threshold scale in the moment-order converse. -/
noncomputable def lowRateLowerOrderRatio (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  (thetaUpper (s x) * (s x + x ^ 4) / 2) / (2 * Real.log 2 * x ^ 2)

/-- The leading coefficient of the lower-tail moment order, divided
by the threshold scale `2 ln 2 · x²`, tends to one. -/
theorem lowRate_lowerOrderRatio_tendsto {b s : ℝ → ℝ}
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧ |s x - b x| ≤ x ^ 4) :
    Tendsto (lowRateLowerOrderRatio s) (𝓝[>] 0) (𝓝 1) := by
  have hLog : (2 * Real.log 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨hS, hPlus⟩ := lowRate_roundedTilt_slopes hchoice
  have h := ((lowRate_thetaUpper_div_tendsto hS).mul hPlus).div_const (2 * Real.log 2)
  rw [← pow_two, Real.sq_sqrt (by positivity), div_self hLog] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
  have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
  unfold lowRateLowerOrderRatio
  field_simp [hx0, hLog] <;> ring

/-- Both orders used by the construction meet the normalized threshold.
The pole-degree correction can only increase the rounded even order. -/
theorem lowRate_order_ge_ratio (s : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (n m μ : ℕ)
    (hθ : 0 ≤ thetaUpper (s x)) :
    lowRateLowerOrderRatio s x * (2 * Real.log 2 * x ^ 2) * ((n : ℝ) * (m : ℝ)) ≤
      (twoSidedMomentOrder n m μ (s x) (s x + x ^ 4) : ℝ) := by
  have hScale : 2 * Real.log 2 * x ^ 2 ≠ 0 := by positivity
  unfold lowRateLowerOrderRatio twoSidedMomentOrder
  rw [div_mul_cancel₀ _ hScale]
  refine le_trans ?_ (le_evenMomentOrder _)
  have heq : thetaUpper (s x) * (s x + x ^ 4) / 2 * ((n : ℝ) * (m : ℝ)) =
      thetaUpper (s x) * ((s x + x ^ 4) * ((n : ℝ) * (m : ℝ)) / 2) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hθ

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateLowerOrderRatio, ``lowRate_lowerOrderRatio_tendsto, ``lowRate_order_ge_ratio] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
