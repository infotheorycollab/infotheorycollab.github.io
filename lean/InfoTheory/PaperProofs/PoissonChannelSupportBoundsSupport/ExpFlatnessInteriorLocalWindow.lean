import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform placement and relative width of a near-peak Gaussian window. -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_local_peak_window {B a θ d : ℝ} {k : ℕ}
    (hB : 0 < B) (ha : 0 < a) (haθ : a ≤ θ) (hθ₁ : θ ≤ 1) (hd : 0 ≤ d) (hda : d ≤ a)
    (hsmall : B ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt a * Real.sqrt B)
    (hwide : B ^ (1 / 4 : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt B)
    (hk : 9 * (k : ℝ) ≤ a * Real.sqrt B) :
    let s := 2 * Real.sqrt (θ * B)
    let h := B ^ (1 / 4 : ℝ) / s
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    h ≤ 1 / 8 ∧ B ^ (1 / 4 : ℝ) = h * s ∧ 36 * (k : ℝ) * h ^ 2 ≤ 1 ∧
      Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ)) ⊆ S := by
  intro s h S
  have hθ := ha.trans_le haθ
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 4 * θ * B := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsa : 2 * (Real.sqrt a * Real.sqrt B) ≤ s := by
    dsimp only [s]
    rw [Real.sqrt_mul hθ.le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt haθ) (Real.sqrt_nonneg B)) (by norm_num)
  have hsmall' : B ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (Real.sqrt a * Real.sqrt B) := by
    simpa only [mul_assoc] using hsmall
  have hsB : s ≤ 2 * Real.sqrt B := by
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₁ hB.le))
      (by norm_num)
  have hh : h ≤ 1 / 8 := by
    dsimp only [h]
    apply (div_le_iff₀ hs).mpr
    linarith only [hsmall', hsa]
  have hpow : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hh, (div_mul_cancel₀ _ hs.ne').symm, ?_, ?_⟩
  · dsimp only [h]
    rw [div_pow, hpow, hs_sq, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * θ * B)).mpr
    have h := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg B)
    have h₂ := mul_le_mul_of_nonneg_right haθ hB.le
    rw [mul_assoc a, ← pow_two, Real.sq_sqrt hB.le] at h
    nlinarith only [h, h₂]
  · intro x hx
    have hdsa : Real.sqrt (d * B) ≤ Real.sqrt a * Real.sqrt B := by
      rw [Real.sqrt_mul hd]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hda) (Real.sqrt_nonneg B)
    have hlo : Real.sqrt a * Real.sqrt B ≤ x := by
      have hn : 0 ≤ Real.sqrt a * Real.sqrt B := by positivity
      linarith only [hx.1, hsmall', hsa, hn]
    have hx₀ : 0 ≤ x := (by positivity : 0 ≤ Real.sqrt a * Real.sqrt B).trans hlo
    change Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B
    rw [abs_of_nonneg hx₀]
    exact ⟨hdsa.trans hlo, by linarith only [hx.2, hsB, hwide]⟩

run_cmd do
  let result := ``fractional_local_peak_window
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
