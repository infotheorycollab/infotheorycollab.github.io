import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridConditionalCovariance
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridRateTests

/-! The four printed properties of each role of the physical hybrid scheme. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem scheme_properties {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) (role : Fin 2) :
    let first := optimalHybridParameters hρ hρ₁ hp hh
    let s := if role = 0 then first else first.swapped
    (∀ i, s.power ρ i = c ρ p ^ 2 + s.digital i ^ 2) ∧
    (s.power ρ 0 + s.power ρ 1) / 2 = p ∧
    (∀ i, s.distortion ρ i = F ρ p (tStar ρ p) ∧
      s.distortion ρ i = Real.sqrt (a ρ * b ρ / C ρ p) + ρ * b ρ / (2 * C ρ p)) ∧
    s.sumSource ρ = s.sumChannel ρ ∧
    (fun z => (s.conditionalAuxCovariance ρ z).det) =ᵐ[stdGaussian HybridSample] (fun _ => 1) ∧
    (∀ i, s.individualSource ρ i < s.individualChannel ρ i) := by
  intro first s
  have hFirst (i : Fin 2) : first.gains i + first.digital i * Real.sqrt (first.q i) = c ρ p :=
    optimalHybrid_equal_analog hρ hρ₁ hp hh i
  have hGain (i : Fin 2) : s.gains i + s.digital i * Real.sqrt (s.q i) = c ρ p := by
    fin_cases role
    · exact hFirst i
    · exact hFirst (1 - i)
  have hPower := hybrid_equal_analog_power s hρ hρ₁ hGain
  have hAvg : (s.power ρ 0 + s.power ρ 1) / 2 = p := by
    rw [hPower 0, hPower 1]
    fin_cases role
    · exact scheme_average_power hρ hρ₁ hp hh
    · change ((c ρ p ^ 2 + d₂ ρ p ^ 2) + (c ρ p ^ 2 + d₁ ρ p ^ 2)) / 2 = p
      rw [add_comm (c ρ p ^ 2 + d₂ ρ p ^ 2)]
      exact scheme_average_power hρ hρ₁ hp hh
  have hDist (i : Fin 2) : s.distortion ρ i = Φ ρ p := by
    have h := (optimalHybrid_roles_power_distortion hρ hρ₁ hp hh).2 i
    fin_cases role
    · exact h.1
    · exact h.2
  have hFormula : Φ ρ p = Real.sqrt (a ρ * b ρ / C ρ p) + ρ * b ρ / (2 * C ρ p) := by
    have hA : a ρ ≠ 0 := by unfold a; positivity
    have hDen : 1 + 2 * p ≠ 0 := by positivity
    have hSqrt : a ρ * b ρ / C ρ p = (1 - ρ) / (1 + 2 * p) := by
      unfold C b
      field_simp [hA, hDen] <;> ring
    rw [hSqrt]
    simp only [Φ, C, a, b, mul_assoc]
  have hRates : GaussianHybridRateTests s ρ ∧ s.sumSource ρ = s.sumChannel ρ := by
    fin_cases role
    · exact optimalHybrid_role_rate_tests hρ hρ₁ hp hh
    · exact optimalHybrid_swapped_rate_tests hρ hρ₁ hp hh
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  have hDet : 0 < (O * Oᵀ) 2 2 ∧ (O * Oᵀ).det = (O * Oᵀ) 2 2 := by
    fin_cases role
    · have h := scheme_actual_covariance_tests hρ hρ₁ hp hh
      exact ⟨h.1, h.2.1⟩
    · have h := scheme_swapped_covariance_tests hρ hρ₁ hp hh
      exact ⟨h.1, h.2.1⟩
  refine ⟨hPower, hAvg, fun i => ⟨(hDist i).trans (outer_value_high hρ hρ₁ hp hh.le).2.symm,
    (hDist i).trans hFormula⟩, hRates.2, ?_, ?_⟩
  · have h := s.conditionalAuxCovariance_det ρ hDet.1.ne'
    change (fun z => (s.conditionalAuxCovariance ρ z).det) =ᵐ[stdGaussian HybridSample]
      fun _ => (O * Oᵀ).det / (O * Oᵀ) 2 2 at h
    rwa [hDet.2, div_self hDet.1.ne'] at h
  · intro i
    have hFin := hRates.1.finiteIndividual i
    exact (ENNReal.toReal_lt_toReal hFin.1 hFin.2).mp (hRates.1.strictIndividual i)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
