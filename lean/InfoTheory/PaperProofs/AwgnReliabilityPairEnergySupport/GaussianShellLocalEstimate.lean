import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellObservation
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellUniformCaps
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeShellAssembly

/-! Scaling and conditional probabilities on the actual saddle rectangle. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The squared threshold can be written as a rational function of the
axial and radial variables and one minus the competitor cosine. -/
theorem gaussian_shell_cap_threshold_sq {x y r : ℝ} (hx : 0 < x) (hx₂ : x < 2)
    (hr : 0 < r) :
    (x * y / (r * Real.sqrt (x * (2 - x)))) ^ 2 = x * y ^ 2 / ((2 - x) * r ^ 2) := by
  have hX : 0 < x * (2 - x) := mul_pos hx (sub_pos.mpr hx₂)
  simp only [div_pow, mul_pow, Real.sq_sqrt hX.le]
  field_simp [hx.ne', (sub_pos.mpr hx₂).ne', hr.ne'] <;> ring

/-- The cap threshold is unchanged by scaling the axial variable and
radius by the same positive factor. -/
theorem gaussian_shell_cap_threshold_rescale {x y r s : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hx : 0 < x) (hx₂ : x < 2) :
    x * (s * y) / ((s * r) * Real.sqrt (x * (2 - x))) =
      x * y / (r * Real.sqrt (x * (2 - x))) := by
  have hX : 0 < Real.sqrt (x * (2 - x)) :=
    Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr hx₂))
  field_simp [hs.ne', hr.ne', hX.ne'] <;> ring

/-- The scaled rectangle lies within one mesh width of the saddle in
both coordinates. -/
theorem gaussian_shell_scaled_rectangle {n : ℕ} (hn : 1 ≤ n) {y r Y ρ : ℝ}
    (hY₀ : Real.sqrt (n : ℝ) * y - (Real.sqrt (n : ℝ))⁻¹ ≤ Y)
    (hY₁ : Y ≤ Real.sqrt (n : ℝ) * y)
    (hρ₀ : Real.sqrt (n : ℝ) * r ≤ ρ)
    (hρ₁ : ρ ≤ Real.sqrt (n : ℝ) * (r + 1 / (n : ℝ))) :
    y - 1 / (n : ℝ) ≤ Y / Real.sqrt (n : ℝ) ∧
      Y / Real.sqrt (n : ℝ) ≤ y ∧
      r ≤ ρ / Real.sqrt (n : ℝ) ∧
      ρ / Real.sqrt (n : ℝ) ≤ r + 1 / (n : ℝ) := by
  let s := Real.sqrt (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr hn'
  have hSq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
  have hInv : 1 / (n : ℝ) * s = s⁻¹ := by
    rw [← hSq]
    field_simp [hs.ne'] <;> ring
  refine ⟨(le_div_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_,
    (le_div_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_⟩
  · rw [sub_mul, hInv, mul_comm y s]
    exact hY₀
  · rw [mul_comm y s]
    exact hY₁
  · rw [mul_comm r s]
    exact hρ₀
  · rw [mul_comm (r + 1 / (n : ℝ)) s]
    exact hρ₁

/-- A spherical cap pulled back to the subtype of unit directions has
the same mass as the coordinate cap under the pushed-forward law. -/
theorem gaussian_shell_direction_cap_real {n : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (u : Fin n → ℝ) (t : ℝ) :
    σ.real {w | t ≤ innerProd w.val.ofLp u} =
      (σ.map (fun w => w.val.ofLp)).real {w | t ≤ innerProd w u} := by
  have hCoord : Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      w.val.ofLp) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp measurable_subtype_coe
  have hCap : MeasurableSet {w : Fin n → ℝ | t ≤ innerProd w u} := by
    unfold innerProd
    exact measurableSet_le measurable_const (by fun_prop)
  rw [Measure.real, Measure.real, Measure.map_apply hCoord hCap]
  rfl

/-- The same push-forward identity applies to a pairwise cap lens. -/
theorem gaussian_shell_direction_lens_real {n : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (u v : Fin n → ℝ) (t s : ℝ) :
    σ.real {w | t ≤ innerProd w.val.ofLp u ∧ s ≤ innerProd w.val.ofLp v} =
      (σ.map (fun w => w.val.ofLp)).real {w | t ≤ innerProd w u ∧ s ≤ innerProd w v} := by
  have hCoord : Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      w.val.ofLp) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp measurable_subtype_coe
  have hCap (e : Fin n → ℝ) (a : ℝ) : MeasurableSet {w : Fin n → ℝ | a ≤ innerProd w e} := by
    unfold innerProd
    exact measurableSet_le measurable_const (by fun_prop)
  have hLens : MeasurableSet {w : Fin n → ℝ | t ≤ innerProd w u ∧ s ≤ innerProd w v} :=
    (hCap u t).inter (hCap v s)
  rw [Measure.real, Measure.real, Measure.map_apply hCoord hLens]
  rfl


/-- Condition on the axial coordinate and radius, using cap and lens
bounds for the coordinate-array image of the direction law. -/
theorem gaussian_shell_conditional_union_ge {n L : ℕ} (hL : 1 ≤ L)
    (μ : Measure (ℝ × Ioi (0 : ℝ))) [IsProbabilityMeasure μ]
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsProbabilityMeasure σ]
    (A : Set (ℝ × Ioi (0 : ℝ))) (hA : MeasurableSet A)
    (u : Fin L → Fin n → ℝ) (t : Fin L → (ℝ × Ioi (0 : ℝ)) → ℝ)
    (ht : ∀ j, Measurable (t j)) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂)
    (hCap : ∀ a ∈ A, ∀ j, q₁ ≤
      (σ.map (fun w => w.val.ofLp)).real {w | t j a ≤ innerProd w (u j)})
    (hLens : ∀ a ∈ A, ∀ j k, j ≠ k →
      (σ.map (fun w => w.val.ofLp)).real
        {w | t j a ≤ innerProd w (u j) ∧ t k a ≤ innerProd w (u k)} ≤ q₂) :
    μ.real A * ((L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁)) ≤
      (μ.prod σ).real {p | ∃ j, t j p.1 ≤ innerProd p.2.val.ofLp (u j)} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let B (j : Fin L) : Set ((ℝ × Ioi (0 : ℝ)) × S) :=
    {p | t j p.1 ≤ innerProd p.2.val.ofLp (u j)}
  have hCoord : Measurable (fun w : S => w.val.ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp measurable_subtype_coe
  have hB (j : Fin L) : MeasurableSet (B j) := by
    have hDot : Measurable (fun w : Fin n → ℝ => innerProd w (u j)) := by unfold innerProd; fun_prop
    exact measurableSet_le ((ht j).comp measurable_fst) (hDot.comp (hCoord.comp measurable_snd))
  have hUnion : (⋃ j, B j) =
      {p | ∃ j, t j p.1 ≤ innerProd p.2.val.ofLp (u j)} := by
    ext p
    simp [B]
  rw [← hUnion]
  refine shell_union_probability_lower_prod hL A hA B hB hq₁ hq₂ ?_ ?_
  · intro a ha j
    change q₁ ≤ σ.real {w | t j a ≤ innerProd w.val.ofLp (u j)}
    rw [gaussian_shell_direction_cap_real]
    exact hCap a ha j
  · intro a ha j k hjk
    change σ.real {w | t j a ≤ innerProd w.val.ofLp (u j) ∧
      t k a ≤ innerProd w.val.ofLp (u k)} ≤ q₂
    rw [gaussian_shell_direction_lens_real]
    exact hLens a ha j k hjk

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
