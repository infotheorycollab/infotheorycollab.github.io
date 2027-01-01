import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarRms

/-! L² approximation by finite scalar grids for the Gaussian Wyner--Ziv code. -/

noncomputable section

open Filter MeasureTheory Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

def gaussianWzGridSpacing (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

def gaussianWzGridRadius (j : ℕ) : ℕ := (j + 1) ^ 2

abbrev GaussianWzGridAlphabet (j : ℕ) := CascadeGridAlphabet (gaussianWzGridRadius j)

def gaussianWzGridQuantize (j : ℕ) : ℝ → GaussianWzGridAlphabet j :=
  cascadeClippedGrid (gaussianWzGridSpacing j) (gaussianWzGridRadius j)

def gaussianWzGridValue (j : ℕ) : GaussianWzGridAlphabet j → ℝ :=
  cascadeGridValue (gaussianWzGridSpacing j) (gaussianWzGridRadius j)

theorem gaussianWzGridQuantize_measurable (j : ℕ) : Measurable (gaussianWzGridQuantize j) :=
  cascade_clipped_grid_measurable _ _

theorem gaussianWzGridSpacing_pos (j : ℕ) : 0 < gaussianWzGridSpacing j := by
  unfold gaussianWzGridSpacing
  positivity

/-- Clipped scalar grids approximate every square-integrable source
or observation in root-mean-square error. -/
theorem gaussianWzGrid_rms_error_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hL : MemLp f 2 μ) :
    Tendsto (fun j => cascadeRms μ (fun ω => f ω - gaussianWzGridValue j (gaussianWzGridQuantize j (f ω))))
      atTop (𝓝 0) := by
  let E (j : ℕ) (ω : Ω) := f ω - gaussianWzGridValue j (gaussianWzGridQuantize j (f ω))
  have hDelta : Tendsto gaussianWzGridSpacing atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hRad (j : ℕ) : (gaussianWzGridRadius j : ℝ) * gaussianWzGridSpacing j = (j : ℝ) + 1 := by
    simp only [gaussianWzGridRadius, gaussianWzGridSpacing, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    field_simp (disch := positivity) <;> ring
  have hT : Tendsto (fun j => (gaussianWzGridRadius j : ℝ) * gaussianWzGridSpacing j) atTop atTop := by
    simp_rw [hRad]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hMeas (j : ℕ) : Measurable (E j) :=
    hf.sub ((measurable_of_finite _).comp ((gaussianWzGridQuantize_measurable j).comp hf))
  have h0 (ω : Ω) : Tendsto (fun j => (E j ω)^2) atTop (𝓝 0) := by
    have h := cascade_clipped_grid_tendsto gaussianWzGridSpacing gaussianWzGridRadius
      (Eventually.of_forall gaussianWzGridSpacing_pos) hDelta hT (f ω)
    simpa only [E, gaussianWzGridValue, gaussianWzGridQuantize, sub_self, zero_pow
      (by norm_num : (2 : ℕ) ≠ 0)] using ((tendsto_const_nhds (x := f ω)).sub h).pow 2
  have hB (j : ℕ) (ω : Ω) : ‖(E j ω)^2‖ ≤ 2 + 2 * (f ω)^2 := by
    have hδ : gaussianWzGridSpacing j ≤ 1 := by
      unfold gaussianWzGridSpacing
      exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h := cascade_clipped_grid_error (gaussianWzGridSpacing_pos j) (gaussianWzGridRadius j) (f ω)
    have hAbs : |E j ω| ≤ 1 + |f ω| := by
      rcases le_or_gt |f ω| ((gaussianWzGridRadius j : ℝ) * gaussianWzGridSpacing j) with ha | ha
      · exact (h.1 ha).trans (by linarith [abs_nonneg (f ω)])
      · rw [show |E j ω| = |f ω| - _ from h.2 ha]
        linarith [show 0 ≤ (gaussianWzGridRadius j : ℝ) * gaussianWzGridSpacing j by
          exact mul_nonneg (Nat.cast_nonneg _) (gaussianWzGridSpacing_pos j).le]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (E j ω), ← sq_abs (f ω)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hAbs 2).trans (by nlinarith [sq_nonneg (|f ω| - 1)])
  have hLim : Tendsto (fun j => ∫ ω, (E j ω)^2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω => 2 + 2 * (f ω)^2) (fun j => ((hMeas j).pow_const 2).aestronglyMeasurable)
      ((integrable_const _).add (hL.integrable_sq.const_mul 2))
      (fun j => ae_of_all _ (hB j)) (ae_of_all _ h0)
  change Tendsto (fun j => sqrt (∫ ω, (E j ω)^2 ∂μ)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hLim

/-- The value produced by any fixed finite grid is bounded and measurable,
even before assuming a moment for the input. -/
theorem gaussianWzGridValue_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (j : ℕ) :
    MemLp (fun ω => gaussianWzGridValue j (gaussianWzGridQuantize j (f ω))) 2 μ := by
  have hMeas := (measurable_of_finite (gaussianWzGridValue j)).comp
    ((gaussianWzGridQuantize_measurable j).comp hf)
  refine MemLp.of_bound hMeas.aestronglyMeasurable
    ((gaussianWzGridRadius j : ℝ) * gaussianWzGridSpacing j) (ae_of_all _ fun z => ?_)
  simpa only [Real.norm_eq_abs, gaussianWzGridValue] using
    cascade_grid_value_abs_le (gaussianWzGridSpacing_pos j).le _ (gaussianWzGridQuantize j (f z))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
