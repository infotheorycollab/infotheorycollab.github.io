/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessCountBoundary
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorMatchedWeight

/-!
# Boundary envelopes and weighted masses for the fractional count norms
-/

open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem withDensity_real_mass_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H) (hw : ∀ᵐ u ∂μ, w u ≤ H) :
    ((μ.withDensity fun u => ENNReal.ofReal (w u)) univ).toReal ≤ H * (μ univ).toReal := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ u, ENNReal.ofReal (w u) ∂μ ≤ ENNReal.ofReal H * μ univ := calc
    _ ≤ ∫⁻ _u, ENNReal.ofReal H ∂μ :=
      lintegral_mono_ae (hw.mono fun _ h => ENNReal.ofReal_le_ofReal h)
    _ = _ := lintegral_const _
  have hfin : ENNReal.ofReal H * μ univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hH])

/-- The gamma-tilted input measures obey the Fourier mass envelope and
both conjugated count sequences obey the discarded-band envelopes. -/
theorem fractional_count_boundary_and_mass (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {B d d₀ a p θ M : ℝ}
    (hB : 1 ≤ B) (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hd : d ≤ d₀ / 2)
    (ha : 0 < a) (hθa : a ≤ θ) (hθp : θ ≤ p) (k : ℕ)
    (hsmall : 2 * (k : ℝ) * (p / θ) ≤ d₀ * B / 1200)
    (hheight : ∀ x : ℝ, 0 < x → x ≤ d₀ → fractionalGammaHeight p θ x ≤ 0)
    (hμ₁ : ∀ᵐ u ∂μ₁, u ∈ Icc (0 : ℝ) B)
    (hμ₂ : ∀ᵐ u ∂μ₂, u ∈ Icc (0 : ℝ) B)
    (hM : (μ₁ univ).toReal + (μ₂ univ).toReal ≤ M * B) :
    let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
    let η := fractionalMatchedOutputWeight d p θ B k
    let ν₁ := μ₁.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let ν₂ := μ₂.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
    ((ν₁ univ).toReal + (ν₂ univ).toReal) ≤ M * B * Real.exp ((p / a) * (k : ℝ)) ∧
    (∀ W ∈ ({Wm, Wp} : Set (ℕ → ℝ)),
      (∀ y : ℕ, (y : ℝ) < d * B → W y ^ 2 ≤ (M * B) ^ 2 * ((y : ℝ) + 1)) ∧
      (∀ y : ℕ, 4 * B < (y : ℝ) →
        W y ^ 2 ≤ (M * B) ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)))) := by
  intro χ η ν₁ ν₂ Wm Wp
  have hB₀ := zero_lt_one.trans_le hB
  have hθ := ha.trans_le hθa
  have hp := hθ.trans_le hθp
  have hC := fractionalGammaNorm_pos (θ := θ) hp hB₀ k
  have hχ₀ (u : ℝ) (hu : 0 ≤ u) : 0 ≤ χ u := gammaInputWeight_nonneg hC.le hu k
  let U := Real.exp ((p / a) * (k : ℝ))
  have hU : 0 ≤ U := Real.exp_nonneg _
  have hsqrt (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (χ u) ≤ U := calc
    _ ≤ Real.exp ((k : ℝ) * (p / θ)) :=
      fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB₀ hu k
    _ ≤ _ := Real.exp_le_exp.mpr (by
      change (k : ℝ) * (p / θ) ≤ (p / a) * (k : ℝ)
      rw [mul_comm (p / a)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le ha hθa) (Nat.cast_nonneg _))
  have hm₁ : (ν₁ univ).toReal ≤ U * (μ₁ univ).toReal :=
    withDensity_real_mass_le μ₁ hU (hμ₁.mono fun u hu => hsqrt u hu.1)
  have hm₂ : (ν₂ univ).toReal ≤ U * (μ₂ univ).toReal :=
    withDensity_real_mass_le μ₂ hU (hμ₂.mono fun u hu => hsqrt u hu.1)
  have hMass : (ν₁ univ).toReal + (ν₂ univ).toReal ≤ M * B * U := by
    calc
      _ ≤ U * (μ₁ univ).toReal + U * (μ₂ univ).toReal := add_le_add hm₁ hm₂
      _ = ((μ₁ univ).toReal + (μ₂ univ).toReal) * U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hU
  refine ⟨hMass, ?_⟩
  let X := fun y => (∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂
  let Y := fun y => (∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂
  have hηlo (y : ℕ) (hy : (y : ℝ) < d * B) : η y = 1 := by
    simp [η, fractionalMatchedOutputWeight, hy]
  have hηhi (y : ℕ) (hy : 4 * B < (y : ℝ)) : η y = Real.exp (-(y : ℝ) / 4) := by
    have hdB : d * B ≤ 4 * B := mul_le_mul_of_nonneg_right (by linarith only [hd, hd₁]) hB₀.le
    simp [η, fractionalMatchedOutputWeight, not_lt.mpr (hdB.trans hy.le), not_le.mpr hy]
  have hX (y : ℕ) : |X y| ≤ M * B := by
    have hP (u : ℝ) (hu : 0 ≤ u) : |poissonPmf u y| ≤ 1 := by
      rw [abs_of_nonneg (poissonPmf_nonneg hu y)]
      exact poissonPmf_le_one hu y
    simpa only [X, mul_one] using abs_integral_difference_le_mass zero_le_one hM
      (hμ₁.mono fun u hu => hP u hu.1) (hμ₂.mono fun u hu => hP u hu.1)
  have hYlo (y : ℕ) (hy : (y : ℝ) < d * B) : |Y y| ≤ M * B := by
    have hP (u : ℝ) (hu : 0 ≤ u) : |χ u * poissonPmf u y| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hχ₀ u hu) (poissonPmf_nonneg hu y))]
      exact fractionalGammaInput_small_count_le_one hθ hθp hB₀ hd₀ hd hu k hsmall hheight hy.le
    simpa only [Y, mul_one] using abs_integral_difference_le_mass zero_le_one hM
      (hμ₁.mono fun u hu => hP u hu.1) (hμ₂.mono fun u hu => hP u hu.1)
  have hupper : 2 * (k : ℝ) * (p / θ) ≤ B / 3 := hsmall.trans (by
    have h := mul_le_mul_of_nonneg_right hd₁ hB₀.le
    linarith only [h, hB₀.le])
  have hYhi (y : ℕ) (hy : 4 * B < (y : ℝ)) : |Y y| ≤ M * B * Real.exp (-(y : ℝ) / 4) := by
    have hP (u : ℝ) (hu : u ∈ Icc (0 : ℝ) B) :
        |χ u * poissonPmf u y| ≤ Real.exp (-(y : ℝ) / 4) := by
      rw [abs_of_nonneg (mul_nonneg (hχ₀ u hu.1) (poissonPmf_nonneg hu.1 y))]
      exact fractionalGammaInput_large_count_le_exp hθ hθp hB₀ hu.1 hu.2 k hupper hy
    exact abs_integral_difference_le_mass (Real.exp_nonneg _) hM (hμ₁.mono hP) (hμ₂.mono hP)
  obtain ⟨hlo, hhi⟩ := conjugated_count_boundary_envelopes hηlo hηhi hX hYlo hYhi
  intro W hW
  simp only [mem_insert_iff, mem_singleton_iff] at hW
  rcases hW with rfl | rfl
  · exact ⟨fun y hy => (hlo y hy).1, fun y hy => (hhi y hy).1⟩
  · exact ⟨fun y hy => (hlo y hy).2, fun y hy => (hhi y hy).2⟩

run_cmd do
  let declaration := ``fractional_count_boundary_and_mass
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
