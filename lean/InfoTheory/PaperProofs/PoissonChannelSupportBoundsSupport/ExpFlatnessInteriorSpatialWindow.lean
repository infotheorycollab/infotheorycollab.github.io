/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialTails
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorGammaEnvelope

/-!
# Fractional gamma tails on the complement of the Gaussian window
-/

open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The fractional gamma weight yields the two one-sided complement bounds
in the Gaussian window lower estimate. Its envelope also applies to the
exact weighted-Poisson inner product. -/
theorem fractionalGamma_gaussian_window_tails
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B d p θ M : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hθ : 0 < θ) (hθp : θ ≤ p) (k : ℕ)
    (hsmall : 2 * (k : ℝ) * (p / θ) ≤ d * B / 1200)
    (hheight : ∀ x : ℝ, 0 < x → x ≤ d → fractionalGammaHeight p θ x ≤ 0)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) B)
    (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) B)
    (hMass : (μ univ).toReal + (ν univ).toReal ≤ M * B) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
    let K := 2 * (k : ℝ) * (p / θ)
    let g := fun x => evenGaussConvMeasure 1 μ x - evenGaussConvMeasure 1 ν x
    let gχ := fun x => evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (χ u))) x -
      evenGaussConvMeasure 1 (ν.withDensity (fun u => ENNReal.ofReal (χ u))) x
    let F := fun x => evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))) x -
      evenGaussConvMeasure 1 (ν.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))) x
    let C := M ^ 2 * (2 * Real.sqrt d + Real.sqrt (Real.pi / (1 / 72)))
    MeasurableSet S ∧ Measurable χ ∧ (∀ u : ℝ, 0 ≤ u → 0 ≤ χ u ∧ χ u ≤ Real.exp K) ∧
      (∫ x in Sᶜ, F x ^ 2) ≤ C * B ^ 3 ∧ -(C * B ^ 3) ≤ ∫ x in Sᶜ, g x * gχ x := by
  intro S χ K g gχ F C
  have hB₀ := zero_lt_one.trans_le hB
  have hp := hθ.trans_le hθp
  have hC₀ := fractionalGammaNorm_pos (θ := θ) hp hB₀ k
  have hχ : Measurable χ := by
    dsimp only [χ]
    unfold gammaInputWeight
    fun_prop
  have hχBound (u : ℝ) (hu : 0 ≤ u) : 0 ≤ χ u ∧ χ u ≤ Real.exp K :=
    ⟨gammaInputWeight_nonneg hC₀.le hu k,
      fractionalGammaInput_le_exp_scale hθ hθp hB₀ hu k⟩
  have hχZero (n : ℕ) : gammaInputWeight (fractionalGammaNorm p θ B n) (fractionalGammaScale θ B n) n 0 ≤ 1 := by
    cases n with
    | zero => simp [gammaInputWeight, fractionalGammaNorm, fractionalGammaScale]
    | succ n =>
      unfold gammaInputWeight
      rw [zero_pow (by omega), mul_zero]
      exact zero_le_one
  have hχNear (u : ℝ) (hu : 0 ≤ u) (hulow : u ≤ d * B) : χ u ≤ 1 := by
    rcases eq_or_lt_of_le hu with rfl | hu₀
    · exact hχZero k
    dsimp only [χ]
    rw [fractionalGammaInput_eq_exp_height hp hθ hB₀ hu₀, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hheight (u / B) (div_pos hu₀ hB₀) ((div_le_iff₀ hB₀).mpr hulow))
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hdB : 0 ≤ d * B := mul_nonneg hd hB₀.le
  have hKNear : K ≤ d * B / 2 := hsmall.trans (by linarith only [hdB])
  have hdB₁ : d * B ≤ B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd₁ hB₀.le
  have hKFar : K ≤ B / 100 := hsmall.trans (by linarith only [hdB₁, hB₀.le])
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have htails := weighted_even_gauss_spatial_tails μ ν hB hd hK₀ hKNear hKFar hμ hν hMass χ hχ
    (fun u hu => (hχBound u hu.1).1) (fun u hu => hχNear u hu.1)
    (fun u hu => (hχBound u hu.1).2)
  exact ⟨hS, hχ, hχBound, htails.2.2.1, (abs_le.mp htails.2.2.2).1⟩

run_cmd do
  let declaration := ``fractionalGamma_gaussian_window_tails
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
