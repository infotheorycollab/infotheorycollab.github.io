import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellCoordinates

/-! Spherical cap and lens probabilities from the classical coordinate density. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The normalized density of a coordinate of a uniform sphere point,
restricted to the interval where the coordinate lies. -/
def sphereCoordinateDensity (n : ℕ) : Measure ℝ :=
  let w (t : ℝ) := (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  let Z := ∫ t in Icc (-1 : ℝ) 1, w t
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun t => ENNReal.ofReal (w t / Z))

private theorem sphereCoordinateDensity_Ici {n : ℕ} (hn : 6 ≤ n) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    (sphereCoordinateDensity n).real (Ici t) = sphereCapBeta n t := by
  let w (u : ℝ) := (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)
  let Z := ∫ u in Icc (-1 : ℝ) 1, w u
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ : 0 < Z := (beta_integral_bounds (by omega : 3 ≤ n)).1
  have hExp : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hCont : Continuous w := by
    unfold w
    exact (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr hExp)
  have hRestrict : Ici t ∩ Icc (-1 : ℝ) 1 = Icc t 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
  have hPos : 0 ≤ᵐ[volume.restrict (Icc t 1)] fun u => w u / Z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact div_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) hZ.le
  rw [Measure.real, sphereCoordinateDensity, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, hRestrict,
    ← ofReal_integral_eq_lintegral_ofReal ((hCont.div_const Z).continuousOn.integrableOn_Icc) hPos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos), integral_div]
  rfl

private theorem sphereCoordinateDensity_singleton (n : ℕ) (t : ℝ) :
    sphereCoordinateDensity n {t} = 0 := by
  unfold sphereCoordinateDensity
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left (by simp)

/-- Lemma 1(2), with the standard spherical coordinate density as input. -/
theorem lemma1_spherical_cap_probability {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) {e : Fin n → ℝ}
    (hDensity : μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Real.exp (-3) / (2 * (n : ℝ)) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) ≤
      μ.real {w | t ≤ innerProd w e} ∧
    μ.real {w | t ≤ innerProd w e} ≤ (1 / t) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  have hMeas : Measurable (fun w => innerProd w e) := by unfold innerProd; fun_prop
  have hCap : μ.real {w | t ≤ innerProd w e} = sphereCapBeta n t := by
    change μ.real ((fun w => innerProd w e) ⁻¹' Ici t) = _
    rw [Measure.real, ← Measure.map_apply hMeas measurableSet_Ici, hDensity,
      ← Measure.real, sphereCoordinateDensity_Ici hn ht₀ ht₁]
  rw [hCap]
  exact lemma1_spherical_cap hn ht₀ ht₁

/-- Lemma 1(3), including the boundary case, from the same coordinate density. -/
theorem lemma1_two_cap_lens_probability {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hDensity : ∀ e : Fin n → ℝ, OnUnitSphere e →
      μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {ψ t : ℝ} (hψ : 0 < ψ) (hψπ : ψ ≤ Real.pi) (hip : innerProd u v ≤ Real.cos ψ)
    (ht : 0 < t) (hle : t ≤ Real.cos (ψ / 2)) :
    μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
      Real.cos (ψ / 2) / t *
        (1 - t ^ 2 / Real.cos (ψ / 2) ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  refine gaussian_shell_lens_probability_le hn μ hUnit ?_ ?_ hu hv hψ hψπ hip ht hle
  · intro e he s hs₀ hs₁
    have hMeas : Measurable (fun w => innerProd w e) := by unfold innerProd; fun_prop
    change μ.real ((fun w => innerProd w e) ⁻¹' Ici s) = _
    rw [Measure.real, ← Measure.map_apply hMeas measurableSet_Ici, hDensity e he,
      ← Measure.real, sphereCoordinateDensity_Ici hn hs₀ hs₁]
  · intro e he
    have hMeas : Measurable (fun w => innerProd w e) := by unfold innerProd; fun_prop
    refine measure_mono_null (show {e} ⊆ (fun w => innerProd w e) ⁻¹' {1} from ?_) ?_
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      change innerProd e e ∈ ({1} : Set ℝ)
      simpa only [Set.mem_singleton_iff, innerProd_self] using (show sqNorm e = 1 from he)
    · rw [← Measure.map_apply hMeas (measurableSet_singleton 1), hDensity e he,
        sphereCoordinateDensity_singleton]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
