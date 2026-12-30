import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolOrthant

/-! Both received parity classes occur in an optimal four-symbol law. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory Real Set

theorem gaussianSignMean_abs_with_sign (t : ℝ) :
    gaussianSignMean t = outputSign (decide (0 ≤ t)) * gaussianSignMean |t| := by
  classical
  rcases le_or_gt 0 t with ht | ht
  · simp [outputSign, ht, abs_of_nonneg ht]
  · have hsign : ¬ (0 : ℝ) ≤ t := not_le.mpr ht
    simp [outputSign, hsign, abs_of_neg ht, gaussianSignMean_odd]

private theorem twoRowCorrelation_eq_parity_and_margins (a₁ a₂ x : Fin 2 → ℝ) :
    reconstructionMoments a₁ a₂ x 1 =
      twoSignProduct (receiveSigns a₁ a₂ x) *
        (gaussianSignMean (absoluteMargins a₁ a₂ x).1 * gaussianSignMean (absoluteMargins a₁ a₂ x).2) := by
  rw [twoRowCorrelation_eq, gaussianSignMean_abs_with_sign (rowReadout a₁ x),
    gaussianSignMean_abs_with_sign (rowReadout a₂ x)]
  unfold twoSignProduct receiveSigns absoluteMargins
  ring

theorem signMean_above_point_eight_two {t : ℝ} (ht : (3/2 : ℝ) ≤ t) :
    (82/100 : ℝ) < gaussianSignMean t := by
  apply lt_of_lt_of_le _ (strictMono_gaussianSignMean.monotone ht)
  have h := gaussianPlus_neg (3/2)
  simp only [gaussianPlus_eq_normalCdf] at h
  unfold gaussianSignMean
  rw [gaussianPlus_eq_normalCdf]
  linarith only [gaussian_tail_lt_four_symbol_threshold, h]

private theorem support_parity_eq_abs_corr {a₁ a₂ x : Fin 2 → ℝ}
    (h : (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x|) :
    (6724/10000 : ℝ) < |reconstructionMoments a₁ a₂ x 1| := by
  have hu : (82/100 : ℝ) < gaussianSignMean (absoluteMargins a₁ a₂ x).1 :=
    signMean_above_point_eight_two h.1.le
  have hv : (82/100 : ℝ) < gaussianSignMean (absoluteMargins a₁ a₂ x).2 :=
    signMean_above_point_eight_two h.2.le
  have hp : 0 < gaussianSignMean (absoluteMargins a₁ a₂ x).1 *
      gaussianSignMean (absoluteMargins a₁ a₂ x).2 := mul_pos (by linarith only [hu]) (by linarith only [hv])
  have hs : |twoSignProduct (receiveSigns a₁ a₂ x)| = 1 := by
    generalize receiveSigns a₁ a₂ x = y
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [twoSignProduct, outputSign]
  rw [twoRowCorrelation_eq_parity_and_margins, abs_mul, hs, one_mul, abs_of_pos hp]
  calc
    _ = (82/100 : ℝ) * (82/100) := by norm_num
    _ < _ := mul_lt_mul hu hv.le (by norm_num) (by linarith only [hu])

private theorem parity_one_or_neg_one (y : Bool × Bool) : twoSignProduct y = 1 ∨ twoSignProduct y = -1 := by
  rcases y with ⟨u,v⟩
  cases u <;> cases v <;> norm_num [twoSignProduct, outputSign]

/-- A law with the localized margins and the small output correlation has
at least one support point of each received parity. -/
theorem exists_support_point_both_receive_parities (a₁ a₂ : Fin 2 → ℝ)
    (μ : ProbabilityMeasure (Fin 2 → ℝ))
    (hM : ∀ x ∈ μ.toMeasure.support, (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x|)
    (hr : |twoOutputCorrelation a₁ a₂ μ| < (11/100 : ℝ)) :
    (∃ x ∈ μ.toMeasure.support, twoSignProduct (receiveSigns a₁ a₂ x) = 1) ∧
      (∃ x ∈ μ.toMeasure.support, twoSignProduct (receiveSigns a₁ a₂ x) = -1) := by
  let f := fun x => reconstructionMoments a₁ a₂ x 1
  let q := fun x => twoSignProduct (receiveSigns a₁ a₂ x)
  have hsign (x : Fin 2 → ℝ) (hx : x ∈ μ.toMeasure.support) (e : ℝ) (he : e = 1 ∨ e = -1)
      (hq : q x = e) : f x = e * |f x| := by
    have hm := hM x hx
    have hU : (82/100 : ℝ) < gaussianSignMean (absoluteMargins a₁ a₂ x).1 :=
      signMean_above_point_eight_two hm.1.le
    have hV : (82/100 : ℝ) < gaussianSignMean (absoluteMargins a₁ a₂ x).2 :=
      signMean_above_point_eight_two hm.2.le
    let s := gaussianSignMean (absoluteMargins a₁ a₂ x).1 * gaussianSignMean (absoluteMargins a₁ a₂ x).2
    have hs : 0 ≤ s := mul_nonneg (by linarith only [hU]) (by linarith only [hV])
    change reconstructionMoments a₁ a₂ x 1 = e * |reconstructionMoments a₁ a₂ x 1|
    rw [twoRowCorrelation_eq_parity_and_margins]
    change q x * s = e * |q x * s|
    rw [hq, abs_mul, abs_of_nonneg hs]
    rcases he with rfl | rfl <;> norm_num
  constructor
  · by_contra! h
    have hAE : ∀ᵐ x ∂μ.toMeasure, f x ≤ -(6724/10000 : ℝ) := by
      filter_upwards [μ.toMeasure.support_mem_ae] with x hx
      have he := (parity_one_or_neg_one (receiveSigns a₁ a₂ x)).resolve_left (h x hx)
      rw [hsign x hx (-1) (Or.inr rfl) he, neg_one_mul]
      exact neg_le_neg (support_parity_eq_abs_corr (hM x hx)).le
    have h := integral_mono_ae (twoRowCorrelation_integrable a₁ a₂ μ) (integrable_const _) hAE
    rw [← twoOutputCorrelation_eq_integral] at h
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
    linarith only [h, (abs_lt.mp hr).1]
  · by_contra! h
    have hAE : ∀ᵐ x ∂μ.toMeasure, (6724/10000 : ℝ) ≤ f x := by
      filter_upwards [μ.toMeasure.support_mem_ae] with x hx
      have he := (parity_one_or_neg_one (receiveSigns a₁ a₂ x)).resolve_right (h x hx)
      rw [hsign x hx 1 (Or.inl rfl) he, one_mul]
      exact (support_parity_eq_abs_corr (hM x hx)).le
    have h := integral_mono_ae (integrable_const _) (twoRowCorrelation_integrable a₁ a₂ μ) hAE
    rw [← twoOutputCorrelation_eq_integral] at h
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
    linarith only [h, (abs_lt.mp hr).2]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianSignMean_abs_with_sign, ``signMean_above_point_eight_two,
      ``exists_support_point_both_receive_parities] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
