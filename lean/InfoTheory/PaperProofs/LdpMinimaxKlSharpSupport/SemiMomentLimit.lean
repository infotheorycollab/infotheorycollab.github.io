import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform small-perturbation moment bounds (Lemma 5)
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Uniform moment bounds for all small `s`, for every `k` with `∑ k_j² ≤ 4 L²`. -/
theorem moments_eventually (ι : Type*) [Fintype ι] {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k : ι → ℝ, ∑ j, k j ^ 2 ≤ 4 * L ^ 2 →
      (∫⁻ z, ENNReal.ofReal (((rat k s z - 1) / s) ^ 4) ∂(stdPi ι) ≤ ENNReal.ofReal (1000 * L ^ 4)) ∧
      (∫⁻ z, ENNReal.ofReal (((rat k s z - 1) / s) ^ 12) ∂(stdPi ι) ≤ ENNReal.ofReal C) ∧
      (∫⁻ z, ENNReal.ofReal ((rat k s z)⁻¹ ^ 6) ∂(stdPi ι) ≤ ENNReal.ofReal C) := by
  let f : ℕ → ℝ → ℝ := fun n s => (n / (1 / (3 * L) - n * s)) ^ n * Real.exp (2 / 3 * s * L - n) *
    (2 * Real.exp (2 / 9))
  let g : ℝ → ℝ := fun s => Real.exp (12 * s ^ 2 * L ^ 2) * (2 * Real.exp (2 / 9))
  have hf : ∀ n : ℕ, ContinuousAt (f n) 0 := by
    intro n
    have h0 : (1 / (3 * L) - n * (0:ℝ)) ≠ 0 := by
      rw [mul_zero, sub_zero]; positivity
    have c1 : Continuous fun s : ℝ => 1 / (3 * L) - n * s := by fun_prop
    have c2 : Continuous fun s : ℝ => Real.exp (2 / 3 * s * L - n) := by fun_prop
    have h1 : ContinuousAt (fun s : ℝ => (n:ℝ) / (1 / (3 * L) - n * s)) 0 :=
      ContinuousAt.div continuousAt_const c1.continuousAt h0
    exact ((h1.pow n).mul c2.continuousAt).mul continuousAt_const
  have hg : ContinuousAt g 0 := by
    have : Continuous g := by simp only [g]; fun_prop
    exact this.continuousAt
  have hf4 : f 4 0 < 1000 * L ^ 4 := by
    have e : f 4 0 = 41472 * (Real.exp (-4) * Real.exp (2/9)) * L ^ 4 := by
      simp only [f]; push_cast
      rw [show (2 / 3 * 0 * L - 4 : ℝ) = -4 by ring, mul_zero, sub_zero]
      field_simp; ring
    rw [e]
    have h1 : Real.exp (2/9) ≤ 9/7 := by
      have := Real.add_one_le_exp (-(2/9) : ℝ)
      have h2 : Real.exp (2/9) * Real.exp (-(2/9)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2/9 : ℝ)]
    have h3 : Real.exp (-4) ≤ 1 / 54.5 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 : (54.5 : ℝ) ≤ Real.exp 4 := by
        rw [h4]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 4)
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h6
    have h7 : Real.exp (-4) * Real.exp (2/9) ≤ 1 / 54.5 * (9/7) := by gcongr
    have h8 : 0 < L ^ 4 := by positivity
    have h9 : 41472 * (Real.exp (-4) * Real.exp (2/9)) < 1000 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h7 (by norm_num)) (by norm_num)
    exact mul_lt_mul_of_pos_right h9 h8
  refine ⟨max (f 12 0 + 1) (g 0 + 1), le_max_of_le_right (by simp only [g]; positivity), ?_⟩
  have e1 := nhdsWithin_le_nhds (s := Ioi (0:ℝ)) ((hf 4).eventually (gt_mem_nhds hf4))
  have e2 := nhdsWithin_le_nhds (s := Ioi (0:ℝ)) ((hf 12).eventually (gt_mem_nhds (lt_add_one (f 12 0))))
  have e3 := nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (hg.eventually (gt_mem_nhds (lt_add_one (g 0))))
  have e4 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 (1 / (3 * L) / 13) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [e1, e2, e3, e4] with s h1 h2 h3 h4 k hk
  have hs := h4.1
  have hs13 : s * 13 < 1 / (3 * L) := by
    have := h4.2; rwa [lt_div_iff₀ (by norm_num)] at this
  refine ⟨?_, ?_, ?_⟩
  · refine (lintegral_ypow hL hk hs (by norm_num : 0 < 4) (by decide) (by push_cast; linarith)).trans
      (ENNReal.ofReal_le_ofReal h1.le)
  · refine (lintegral_ypow hL hk hs (by norm_num : 0 < 12) (by decide) (by push_cast; linarith)).trans
      (ENNReal.ofReal_le_ofReal (h2.le.trans (le_max_left _ _)))
  · refine (lintegral_rat_inv hL hk hs (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (h3.le.trans (le_max_right _ _)))


end InfoTheory.PaperProofs.LdpMinimaxKlSharp
