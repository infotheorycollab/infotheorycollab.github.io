import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellCoordinates

/-! Probability normalization of the two factors of a Gaussian polar law. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The radial and spherical factors of the standard Gaussian can each be
normalized to probability measures without changing their product. -/
theorem gaussian_standard_polar_probability_product {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere
    let ρ := (Measure.volumeIoiPow (n - 1)).withDensity (fun r : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2)))
    let σ₁ := (σ Set.univ)⁻¹ • σ
    let ρ₁ := (ρ Set.univ)⁻¹ • ρ
    IsProbabilityMeasure σ₁ ∧ IsProbabilityMeasure ρ₁ ∧
      (σ₁.prod ρ₁).map (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
        p.2.val • p.1.val) = stdGaussian E := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  let ρ := (Measure.volumeIoiPow (n - 1)).withDensity (fun r : Ioi (0 : ℝ) =>
    ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2)))
  let k (p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)) : E := p.2.val • p.1.val
  have hk : Measurable k := by unfold k; fun_prop
  have hMap : (σ.prod ρ).map k = stdGaussian E := gaussian_standard_polar_product hn
  have hMass : σ univ * ρ univ = 1 := by
    have h := congrArg (fun m : Measure E => m univ) hMap
    rw [Measure.map_apply hk MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod] at h
    simpa using h
  have hσ₀ : σ univ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hMass
    exact zero_ne_one hMass
  have hρ₀ : ρ univ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hMass
    exact zero_ne_one hMass
  have hσTop : σ univ ≠ ⊤ := measure_ne_top σ _
  have hρTop : ρ univ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top hσ₀] at hMass
    exact ENNReal.top_ne_one hMass
  letI : IsFiniteMeasure ρ := ⟨hρTop.lt_top⟩
  let σ₁ := (σ univ)⁻¹ • σ
  let ρ₁ := (ρ univ)⁻¹ • ρ
  letI : IsProbabilityMeasure σ₁ :=
    ⟨by rw [show σ₁ = (σ univ)⁻¹ • σ from rfl, Measure.smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel hσ₀ hσTop]⟩
  letI : IsProbabilityMeasure ρ₁ :=
    ⟨by rw [show ρ₁ = (ρ univ)⁻¹ • ρ from rfl, Measure.smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel hρ₀ hρTop]⟩
  have hScale : (σ univ)⁻¹ * (ρ univ)⁻¹ = 1 := by
    calc
      _ = ((σ univ)⁻¹ * (ρ univ)⁻¹) * (σ univ * ρ univ) := by rw [hMass, mul_one]
      _ = ((σ univ)⁻¹ * σ univ) * ((ρ univ)⁻¹ * ρ univ) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hσ₀ hσTop, ENNReal.inv_mul_cancel hρ₀ hρTop, one_mul]
  have hProd : σ₁.prod ρ₁ = σ.prod ρ := by
    symm
    apply Measure.prod_eq
    intro A B _ _
    rw [Measure.prod_prod]
    simp only [σ₁, ρ₁, Measure.smul_apply, smul_eq_mul]
    calc
      _ = ((σ univ)⁻¹ * (ρ univ)⁻¹) * (σ A * ρ B) := by ac_rfl
      _ = _ := by rw [hScale, one_mul]
  exact ⟨inferInstance, inferInstance, by rw [hProd, hMap]⟩

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
