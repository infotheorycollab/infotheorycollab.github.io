import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! One clipped tail depth works for the full range of sharp polar thresholds. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The final cut controls the normalized mixed fraction through the end
    of the actual tree, even when its unclipped depth exceeds that tree. -/
theorem mixture_sharp_tail_cut :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ {m : ℕ} (μ : ProbabilityMeasure OverlapLabel) {f : ℝ},
      2 ≤ m → 1 ≤ f →
      let B := Real.logb 2 ((m : ℝ) + f)
      let tail := min m ⌈C * Real.logb 2 ((m : ℝ) + f + 2)⌉₊
      (tail : ℝ) ≤ (2 * C + 1) * B ∧
      (∀ η : ℝ, η ≤ 1 → ⌈(2 + η) * B⌉₊ ≤ m → ⌈(2 + η) * B⌉₊ ≤ tail) ∧
      (∀ j, tail ≤ j → j < m →
        (mixedDensity (mixtureThresholdInformation μ f : Word m → Prop) j : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2)) := by
  obtain ⟨rho,hRho,hStep⟩ := mixture_sqrtEntropyPotential_contraction
  obtain ⟨C,hC,hCeil⟩ := polarStageDepth_log_bound hRho
  refine ⟨C,hC,?_⟩
  intro m μ f hm hf
  dsimp only
  let x := (m : ℝ) + f
  let B := Real.logb 2 x
  let s := ⌈C * Real.logb 2 (x + 2)⌉₊
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 2 ≤ x := by dsimp [x]; linarith only [hmR,hf]
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hB₁ : 1 ≤ B := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 2) hx
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hBmin : B ≤ Real.logb 2 (x + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith only [hx]) (by linarith)
  have hBmax : Real.logb 2 (x + 2) ≤ 2 * B := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by linarith only [hx] : 0 < x + 2) (show x + 2 ≤ 2 * x by linarith only [hx])
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith only [hx]),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    change _ ≤ 1 + B at h
    linarith only [h,hB₁]
  refine ⟨?_,?_,?_⟩
  · change ((min m s : ℕ) : ℝ) ≤ (2 * C + 1) * B
    have hMin : ((min m s : ℕ) : ℝ) ≤ s := by exact_mod_cast min_le_right m s
    have hUpper : (s : ℝ) ≤ C * Real.logb 2 (x + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hC₀ (by linarith only [hBmin,hB₁]))).le
    have hProd := mul_le_mul_of_nonneg_left hBmax hC₀
    nlinarith only [hMin,hUpper,hProd,hB₁]
  · intro η hη hLate
    change ⌈(2 + η) * B⌉₊ ≤ min m s
    apply le_min hLate
    unfold s
    apply Nat.ceil_mono
    have hFirst : (2 + η) * B ≤ C * B :=
      mul_le_mul_of_nonneg_right (by linarith only [hη,hC]) (zero_le_one.trans hB₁)
    exact hFirst.trans (mul_le_mul_of_nonneg_left hBmin hC₀)
  · intro j hj hjm
    change min m s ≤ j at hj
    have hs : s ≤ j := by
      rcases le_total m s with h | h
      · rw [min_eq_left h] at hj
        exact False.elim ((not_le_of_gt hjm) hj)
      · rwa [min_eq_right h] at hj
    have hDepth := hCeil (m : ℝ) (x + 2) hmR (by dsimp [x]; linarith only [hf])
    change polarPrefixDepth rho m (polarSuffixDepth (x + 2)) + polarSuffixDepth (x + 2) ≤ s at hDepth
    exact mixture_mixedDensity_tail μ f hm hf hjm hRho hStep (hDepth.trans hs)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
