import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowDual

/-! Correlation as an actual Borel input expectation in the two-row channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalCdf normalCdf_pos normalPdf_pos hasDerivAt_normalCdf)
open scoped BigOperators

variable {n : ℕ}

/-- Conditional mean of one Gaussian-perturbed sign. -/
noncomputable def gaussianSignMean (t : ℝ) : ℝ := 2 * gaussianPlus t - 1

theorem gaussianSignMean_odd (t : ℝ) : gaussianSignMean (-t) = -gaussianSignMean t := by
  unfold gaussianSignMean
  rw [gaussianPlus_neg]
  ring

@[simp] theorem gaussianSignMean_zero : gaussianSignMean 0 = 0 := by
  have h := gaussianSignMean_odd 0
  rw [neg_zero] at h
  linarith only [h]

theorem gaussianSignMean_mem (t : ℝ) : gaussianSignMean t ∈ Ioo (-1) 1 := by
  have hp (u : ℝ) : 0 < gaussianPlus u := by rw [gaussianPlus_eq_normalCdf]; exact normalCdf_pos u
  have hq : gaussianPlus t < 1 := by linarith only [hp (-t), gaussianPlus_neg t]
  unfold gaussianSignMean
  exact ⟨by linarith only [hp t], by linarith only [hq]⟩

theorem gaussianSignMean_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianSignMean (2 * InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalPdf t) t := by
  have hplus : gaussianPlus = normalCdf := funext gaussianPlus_eq_normalCdf
  change HasDerivAt (fun u => 2 * gaussianPlus u - 1) _ t
  rw [hplus]
  exact ((hasDerivAt_normalCdf t).const_mul 2).sub_const 1

theorem strictMono_gaussianSignMean : StrictMono gaussianSignMean := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(gaussianSignMean_hasDerivAt t).deriv]
  exact mul_pos (by norm_num) (normalPdf_pos t)

theorem continuous_gaussianSignMean : Continuous gaussianSignMean :=
  continuous_iff_continuousAt.mpr fun t => (gaussianSignMean_hasDerivAt t).continuousAt

theorem twoRowCorrelation_eq (a₁ a₂ x : Fin n → ℝ) :
    reconstructionMoments a₁ a₂ x 1 =
      gaussianSignMean (rowReadout a₁ x) * gaussianSignMean (rowReadout a₂ x) := rfl

theorem abs_twoRowCorrelation_le (a₁ a₂ x : Fin n → ℝ) :
    |reconstructionMoments a₁ a₂ x 1| ≤ 1 := by
  have h t : |gaussianSignMean t| ≤ 1 :=
    abs_le.mpr ⟨(gaussianSignMean_mem t).1.le, (gaussianSignMean_mem t).2.le⟩
  rw [twoRowCorrelation_eq, abs_mul]
  simpa using mul_le_mul (h (rowReadout a₁ x)) (h (rowReadout a₂ x)) (abs_nonneg _) zero_le_one

theorem continuous_twoRowCorrelation (a₁ a₂ : Fin n → ℝ) :
    Continuous (fun x => reconstructionMoments a₁ a₂ x 1) := by
  have hrow (a : Fin n → ℝ) : Continuous (rowReadout a) := by unfold rowReadout; fun_prop
  simp_rw [twoRowCorrelation_eq]
  exact (continuous_gaussianSignMean.comp (hrow a₁)).mul (continuous_gaussianSignMean.comp (hrow a₂))

private theorem pointCorrelation_fourMasses (a₁ a₂ x : Fin n → ℝ) :
    reconstructionMoments a₁ a₂ x 1 =
      gaussianMimoMass ![a₁, a₂] x ![false, false] +
        gaussianMimoMass ![a₁, a₂] x ![true, true] -
        gaussianMimoMass ![a₁, a₂] x ![false, true] -
        gaussianMimoMass ![a₁, a₂] x ![true, false] := by
  rw [gaussianMimoMass_twoRows a₁ a₂ x (false, false),
    gaussianMimoMass_twoRows a₁ a₂ x (true, true),
    gaussianMimoMass_twoRows a₁ a₂ x (false, true),
    gaussianMimoMass_twoRows a₁ a₂ x (true, false)]
  simp only [twoRowKernel_eq_moments, outputSign, Bool.false_eq_true, ↓reduceIte]
  ring

theorem twoRowCorrelation_integrable (a₁ a₂ : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)) :
    Integrable (fun x => reconstructionMoments a₁ a₂ x 1) μ.toMeasure := by
  simp_rw [pointCorrelation_fourMasses]
  exact (((gaussianMimoMass_integrable ![a₁, a₂] μ ![false, false]).add
    (gaussianMimoMass_integrable ![a₁, a₂] μ ![true, true])).sub
    (gaussianMimoMass_integrable ![a₁, a₂] μ ![false, true])).sub
    (gaussianMimoMass_integrable ![a₁, a₂] μ ![true, false])

/-- The observed sign correlation is the input expectation of the conditional product. -/
theorem twoOutputCorrelation_eq_integral (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutputCorrelation a₁ a₂ μ = ∫ x, reconstructionMoments a₁ a₂ x 1 ∂μ.toMeasure := by
  let p₀₀ := fun x => gaussianMimoMass ![a₁, a₂] x ![false, false]
  let p₁₁ := fun x => gaussianMimoMass ![a₁, a₂] x ![true, true]
  let p₀₁ := fun x => gaussianMimoMass ![a₁, a₂] x ![false, true]
  let p₁₀ := fun x => gaussianMimoMass ![a₁, a₂] x ![true, false]
  have hp₀₀ : Integrable p₀₀ μ.toMeasure :=
    gaussianMimoMass_integrable ![a₁, a₂] μ ![false, false]
  have hp₁₁ : Integrable p₁₁ μ.toMeasure :=
    gaussianMimoMass_integrable ![a₁, a₂] μ ![true, true]
  have hp₀₁ : Integrable p₀₁ μ.toMeasure :=
    gaussianMimoMass_integrable ![a₁, a₂] μ ![false, true]
  have hp₁₀ : Integrable p₁₀ μ.toMeasure :=
    gaussianMimoMass_integrable ![a₁, a₂] μ ![true, false]
  have hadd := integral_add hp₀₀ hp₁₁
  have hsub₁ := integral_sub (hp₀₀.add hp₁₁) hp₀₁
  have hsub₂ := integral_sub ((hp₀₀.add hp₁₁).sub hp₀₁) hp₁₀
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub₁ hsub₂
  simp_rw [pointCorrelation_fourMasses]
  change _ = ∫ x, p₀₀ x + p₁₁ x - p₀₁ x - p₁₀ x ∂μ.toMeasure
  rw [hsub₂, hsub₁, hadd]
  rfl

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianSignMean_mem, ``gaussianSignMean_hasDerivAt, ``strictMono_gaussianSignMean,
      ``abs_twoRowCorrelation_le, ``continuous_twoRowCorrelation, ``twoRowCorrelation_integrable,
      ``twoOutputCorrelation_eq_integral] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
