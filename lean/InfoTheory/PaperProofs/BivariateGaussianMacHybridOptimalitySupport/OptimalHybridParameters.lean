import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridCodingModel

/-! The optimizer's two roles in the physical Gaussian hybrid model. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

namespace GaussianHybridParameters

def swapped (s : GaussianHybridParameters) : GaussianHybridParameters where
  q := fun i => s.q (1 - i)
  gains := fun i => s.gains (1 - i)
  digital := fun i => s.digital (1 - i)
  q_pos := fun i => s.q_pos (1 - i)

end GaussianHybridParameters

def optimalHybridParameters {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) : GaussianHybridParameters where
  q := ![q₁ ρ p, q₂ ρ p]
  gains := ![g₁ ρ p, g₂ ρ p]
  digital := ![d₁ ρ p, d₂ ρ p]
  q_pos := by
    intro i
    obtain ⟨h₁, h₂⟩ := quantizers_pos hρ hρ₁ hp hh
    fin_cases i
    exacts [h₁, h₂]

theorem hybrid_equal_analog_input (s : GaussianHybridParameters) (ρ c : ℝ)
    (hGain : ∀ i, s.gains i + s.digital i * Real.sqrt (s.q i) = c) (i : Fin 2)
    (z : HybridSample) :
    s.input ρ i z = c * GaussianHybridParameters.source ρ z i +
      s.digital i * z (![2, 3] i) := by
  rw [GaussianHybridParameters.input, s.aux_eq]
  calc
    _ = (s.gains i + s.digital i * Real.sqrt (s.q i)) *
        GaussianHybridParameters.source ρ z i + s.digital i * z (![2, 3] i) := by ring
    _ = _ := by rw [hGain]

theorem optimalHybrid_equal_analog {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) (i : Fin 2) :
    let s := optimalHybridParameters hρ hρ₁ hp hh
    s.gains i + s.digital i * Real.sqrt (s.q i) = c ρ p := by
  let s := optimalHybridParameters hρ hρ₁ hp hh
  change s.gains i + s.digital i * Real.sqrt (s.q i) = c ρ p
  obtain ⟨hq₁, hq₂⟩ := quantizers_pos hρ hρ₁ hp hh
  fin_cases i
  · change g₁ ρ p + (c ρ p - g₁ ρ p) / Real.sqrt (q₁ ρ p) * Real.sqrt (q₁ ρ p) = c ρ p
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq₁).ne']
    ring
  · change g₂ ρ p + (c ρ p - g₂ ρ p) / Real.sqrt (q₂ ρ p) * Real.sqrt (q₂ ρ p) = c ρ p
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq₂).ne']
    ring

theorem hybrid_equal_analog_power (s : GaussianHybridParameters) {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hGain : ∀ i, s.gains i + s.digital i * Real.sqrt (s.q i) = c) (i : Fin 2) :
    s.power ρ i = c ^ 2 + s.digital i ^ 2 := by
  unfold GaussianHybridParameters.power
  simp_rw [hybrid_equal_analog_input s ρ c hGain i]
  fin_cases i
  · exact hybrid_input_power ρ c (s.digital 0) (s.digital 1) hρ hρ₁ 0
  · exact hybrid_input_power ρ c (s.digital 0) (s.digital 1) hρ hρ₁ 1

theorem hybrid_distortion_of_gains (s : GaussianHybridParameters) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p)
    (hQ : ∀ i, s.q i + s.gains i ^ 2 = K₀ ρ p)
    (hProd : s.gains 0 * s.gains 1 = γ ρ p) (i : Fin 2) :
    s.distortion ρ i = Φ ρ p := by
  rw [← (outer_value_high hρ hρ₁ hp hh).2]
  exact hybrid_source_posterior_distortion hρ hρ₁ hp hh (s.q_pos 0).le (s.q_pos 1).le
    (hQ 0) (hQ 1) hProd i

/-- Both assignments of the unequal quantizers and digital powers produce
the same distortions. Swapping roles exchanges their user powers. -/
theorem optimalHybrid_roles_power_distortion {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let role₁ := optimalHybridParameters hρ hρ₁ hp hh
    let role₂ := role₁.swapped
    (∀ i, (role₁.power ρ i + role₂.power ρ i) / 2 = p) ∧
    (∀ i, role₁.distortion ρ i = Φ ρ p ∧ role₂.distortion ρ i = Φ ρ p) := by
  intro role₁ role₂
  have hGain₁ (i : Fin 2) :
      role₁.gains i + role₁.digital i * Real.sqrt (role₁.q i) = c ρ p :=
    optimalHybrid_equal_analog hρ hρ₁ hp hh i
  have hGain₂ (i : Fin 2) :
      role₂.gains i + role₂.digital i * Real.sqrt (role₂.q i) = c ρ p := hGain₁ (1 - i)
  have hPower₁ := hybrid_equal_analog_power role₁ hρ hρ₁ hGain₁
  have hPower₂ := hybrid_equal_analog_power role₂ hρ hρ₁ hGain₂
  have hQ₁ (i : Fin 2) : role₁.q i + role₁.gains i ^ 2 = K₀ ρ p := by
    fin_cases i
    · change q₁ ρ p + g₁ ρ p ^ 2 = K₀ ρ p
      unfold q₁
      ring
    · change q₂ ρ p + g₂ ρ p ^ 2 = K₀ ρ p
      unfold q₂
      ring
  have hQ₂ (i : Fin 2) : role₂.q i + role₂.gains i ^ 2 = K₀ ρ p := hQ₁ (1 - i)
  have hProd₁ : role₁.gains 0 * role₁.gains 1 = γ ρ p :=
    (gain_sum_product hρ hρ₁ hp hh.le).2
  have hProd₂ : role₂.gains 0 * role₂.gains 1 = γ ρ p := by
    change g₂ ρ p * g₁ ρ p = γ ρ p
    rw [mul_comm]
    exact hProd₁
  refine ⟨?_, fun i => ⟨hybrid_distortion_of_gains role₁ hρ hρ₁ hp hh.le hQ₁ hProd₁ i,
    hybrid_distortion_of_gains role₂ hρ hρ₁ hp hh.le hQ₂ hProd₂ i⟩⟩
  intro i
  rw [hPower₁ i, hPower₂ i]
  fin_cases i
  · exact scheme_average_power hρ hρ₁ hp hh
  · change ((c ρ p ^ 2 + d₂ ρ p ^ 2) + (c ρ p ^ 2 + d₁ ρ p ^ 2)) / 2 = p
    rw [add_comm (c ρ p ^ 2 + d₂ ρ p ^ 2)]
    exact scheme_average_power hρ hρ₁ hp hh

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
