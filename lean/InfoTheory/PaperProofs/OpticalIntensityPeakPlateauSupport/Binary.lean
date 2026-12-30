import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Mixture

/-! # Two-level inputs `(1-p) δ₀ + p δ_a` -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-- The two-level law with upper level `a` used with probability `p`. -/
def twoLevel (a p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac a

/-- Its output density. -/
def twoDensity (a p y : ℝ) : ℝ := (1 - p) * normalPdf y + p * normalPdf (y - a)

variable {a p : ℝ}

lemma twoLevel_prob (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (twoLevel a p) := by
  constructor
  simp only [twoLevel, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

lemma twoLevel_lintegral (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(twoLevel a p) = ENNReal.ofReal (1 - p) * f 0 + ENNReal.ofReal p * f a := by
  simp only [twoLevel, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma twoLevel_integrable (f : ℝ → ℝ) : Integrable f (twoLevel a p) := by
  unfold twoLevel
  exact ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

lemma twoLevel_integral (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoLevel a p) = (1 - p) * f 0 + p * f a := by
  unfold twoLevel
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp

lemma twoLevel_feasible {S : Set ℝ} {m : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hS0 : (0 : ℝ) ∈ S)
    (hSa : a ∈ S) (hm : p * a ≤ m) : Feasible S m (twoLevel a p) := by
  refine ⟨twoLevel_prob h0 h1, ?_, twoLevel_integrable _, ?_⟩
  · unfold twoLevel
    rw [ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
      · rw [ae_dirac_eq]; simpa
  · rw [twoLevel_integral h0 h1]; simpa using hm

lemma twoDensity_pos (h0 : 0 ≤ p) (h1 : p < 1) (y : ℝ) : 0 < twoDensity a p y := by
  have := normalPdf_pos y
  have := normalPdf_pos (y - a)
  unfold twoDensity
  have : 0 < (1 - p) * normalPdf y := mul_pos (by linarith) (by assumption)
  positivity

lemma twoDensity_measurable : Measurable (twoDensity a p) := by
  have : Measurable normalPdf := continuous_normalPdf.measurable
  unfold twoDensity; fun_prop

lemma twoDensity_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : ℝ) : twoDensity a p y ≤ peakDensity := by
  have h2 := normalPdf_le y
  have h3 := normalPdf_le (y - a)
  unfold twoDensity
  nlinarith

lemma output_twoLevel (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    output (twoLevel a p) = law (twoDensity a p) := by
  have hmp : Measurable normalPdf := continuous_normalPdf.measurable
  have hg : ∀ (x : ℝ) (s : Set ℝ), MeasurableSet s →
      gaussianReal x 1 s = ∫⁻ y in s, ENNReal.ofReal (normalPdf (y - x)) := by
    intro x s _
    rw [gaussianReal_apply x one_ne_zero]
    refine lintegral_congr fun y => ?_
    simp [gaussianPDF, normalPdf, gaussianPDFReal]
  ext s hs
  rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, twoLevel_lintegral, law,
    withDensity_apply _ hs]
  simp only [channel_apply]
  rw [hg 0 s hs, hg a s hs, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (normalPdf_pos _).le)
      (mul_nonneg h0 (normalPdf_pos _).le)]
  simp [twoDensity]

lemma log_twoDensity_integrable (h0 : 0 ≤ p) (h1 : p < 1) (x : ℝ) :
    Integrable (fun z => Real.log (twoDensity a p (x + z))) noise := by
  let g := fun z : ℝ => Real.log (1 - p) + Real.log (normalPdf (x + z))
  have hg : Integrable g noise := by
    refine (integrable_noise_quad (Real.log (1 - p) - Real.log (2 * Real.pi) / 2 - x ^ 2 / 2)
      (-x) (-1 / 2)).congr (ae_of_all _ fun z => ?_)
    simp only [g, log_normalPdf]; ring
  refine Integrable.mono' ((integrable_const |Real.log peakDensity|).add hg.abs) ?_
    (ae_of_all _ fun z => ?_)
  · exact (twoDensity_measurable.comp (measurable_const_add x)).log.aestronglyMeasurable
  · have hl : g z ≤ Real.log (twoDensity a p (x + z)) := by
      simp only [g]
      rw [← Real.log_mul (by linarith) (normalPdf_pos _).ne']
      refine Real.log_le_log (mul_pos (by linarith) (normalPdf_pos _)) ?_
      unfold twoDensity
      have := mul_nonneg h0 (normalPdf_pos (x + z - a)).le
      linarith
    have hu : Real.log (twoDensity a p (x + z)) ≤ Real.log peakDensity :=
      Real.log_le_log (twoDensity_pos h0 h1 _) (twoDensity_le h0 h1.le _)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (g z), abs_nonneg (Real.log peakDensity)]
    · linarith [le_abs_self (Real.log peakDensity), abs_nonneg (g z)]

lemma law_twoDensity_prob (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (law (twoDensity a p)) := by
  have := twoLevel_prob (a := a) h0 h1
  rw [← output_twoLevel h0 h1]; infer_instance

lemma klDiv_twoLevel (h0 : 0 ≤ p) (h1 : p < 1) (x : ℝ) :
    klDiv (gaussianReal x 1) (output (twoLevel a p)) =
      ENNReal.ofReal (divergence (twoDensity a p) x) := by
  have := law_twoDensity_prob (a := a) h0 h1.le
  rw [output_twoLevel h0 h1.le]
  exact klDiv_gaussian_law twoDensity_measurable (twoDensity_pos h0 h1) x
    (log_twoDensity_integrable h0 h1 x)

lemma info_twoLevel (h0 : 0 ≤ p) (h1 : p < 1) :
    info (twoLevel a p) =
      ENNReal.ofReal (1 - p) * ENNReal.ofReal (divergence (twoDensity a p) 0) +
        ENNReal.ofReal p * ENNReal.ofReal (divergence (twoDensity a p) a) := by
  have := twoLevel_prob (a := a) h0 h1.le
  rw [info_eq_lintegral, twoLevel_lintegral, klDiv_twoLevel h0 h1, klDiv_twoLevel h0 h1]

/-- The upper level sees divergence at least `-ln (p + exp(-a²/2)) - a/√(2π)`. -/
theorem divergence_two_ge (ha : 0 ≤ a) (h0 : 0 < p) (h1 : p < 1) :
    -Real.log (p + Real.exp (-a ^ 2 / 2)) - a * peakDensity ≤ divergence (twoDensity a p) a := by
  let F := fun z : ℝ => -Real.log (p + Real.exp (-a ^ 2 / 2)) - a * max (0 + -z) 0
  have hr : Integrable (fun z : ℝ => max (0 + -z) 0) noise :=
    ((integrable_const 0).add integrable_noise_id.neg).pos_part
  have hF : Integrable F noise := (integrable_const _).sub (hr.const_mul a)
  have hneg : noise.map (fun z => -z) = noise := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmax : ∫ z, max (0 + -z) 0 ∂noise = peakDensity := by
    have h2 := integral_map (μ := noise) (φ := fun z : ℝ => -z) (f := fun z : ℝ => max (0 + z) 0)
      (by fun_prop) (by fun_prop)
    rw [hneg, integral_ramp] at h2
    rw [← h2]; simp [ramp, normalPdf_zero]
  have hv : ∫ z, F z ∂noise = -Real.log (p + Real.exp (-a ^ 2 / 2)) - a * peakDensity := by
    have e1 : ∫ z, F z ∂noise = ∫ _, -Real.log (p + Real.exp (-a ^ 2 / 2)) ∂noise -
        ∫ z, a * max (0 + -z) 0 ∂noise := integral_sub (integrable_const _) (hr.const_mul a)
    rw [e1, integral_const_mul, hmax]; simp
  rw [← hv]
  refine integral_mono hF
    (integrable_log_normalPdf.sub (log_twoDensity_integrable h0.le h1 a)) fun z => ?_
  have hK : 0 < p + Real.exp (-a ^ 2 / 2) := by positivity
  have hkey : twoDensity a p (a + z) ≤
      normalPdf z * ((p + Real.exp (-a ^ 2 / 2)) * Real.exp (a * max (0 + -z) 0)) := by
    have e1 : normalPdf (a + z) = normalPdf z * (Real.exp (-a ^ 2 / 2) * Real.exp (a * -z)) := by
      rw [normalPdf_formula, normalPdf_formula, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have e2 : Real.exp (a * -z) ≤ Real.exp (a * max (0 + -z) 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp) ha)
    have e3 : (1 : ℝ) ≤ Real.exp (a * max (0 + -z) 0) :=
      Real.one_le_exp (mul_nonneg ha (le_max_right _ _))
    have hz := normalPdf_pos z
    have he := Real.exp_pos (-a ^ 2 / 2)
    have hz' := Real.exp_pos (a * -z)
    unfold twoDensity
    rw [show a + z - a = z by ring, e1]
    have e4 : (1 - p) * (Real.exp (-a ^ 2 / 2) * Real.exp (a * -z)) + p ≤
        (p + Real.exp (-a ^ 2 / 2)) * Real.exp (a * max (0 + -z) 0) := by
      have h5 : (1 - p) * (Real.exp (-a ^ 2 / 2) * Real.exp (a * -z)) ≤
          Real.exp (-a ^ 2 / 2) * Real.exp (a * -z) :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left e2 he.le
      have h7 := mul_le_mul_of_nonneg_left e3 h0.le
      linarith
    calc _ = normalPdf z * ((1 - p) * (Real.exp (-a ^ 2 / 2) * Real.exp (a * -z)) + p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 hz.le
  have hlog := Real.log_le_log (twoDensity_pos h0.le h1 _) hkey
  rw [Real.log_mul (normalPdf_pos z).ne' (by positivity), Real.log_mul hK.ne' (Real.exp_ne_zero _),
    Real.log_exp] at hlog
  simp only [F]
  linarith

/-- Achievable information of a two-level input. -/
theorem info_two_ge (ha : 0 ≤ a) (h0 : 0 < p) (h1 : p < 1) :
    ENNReal.ofReal (p * (-Real.log (p + Real.exp (-a ^ 2 / 2)) - a * peakDensity)) ≤
      info (twoLevel a p) := by
  rw [info_twoLevel h0.le h1, ENNReal.ofReal_mul h0.le]
  exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal (divergence_two_ge ha h0 h1)) _).trans
    le_add_self

/-- With peak `R` the information is at most `R m / 2`. -/
theorem capPeak_le_half {R m : ℝ} (hR : 0 ≤ R) : capPeak R m ≤ ENNReal.ofReal (R / 2 * m) := by
  have hl : law normalPdf = noise := by
    rw [noise, gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hprob : IsProbabilityMeasure (law normalPdf) := by rw [hl]; infer_instance
  have h := capacityOn_le_of_affine (S := Icc 0 R) (m := m) Icc_subset_Ici_self le_rfl
    (show 0 ≤ R / 2 by linarith) (law normalPdf) (fun x hx => by
      have hint : Integrable (fun z => Real.log (normalPdf (x + z))) noise := by
        refine (integrable_noise_quad (-(Real.log (2 * Real.pi) / 2) - x ^ 2 / 2)
          (-x) (-1 / 2)).congr (ae_of_all _ fun z => ?_)
        simp only [log_normalPdf]; ring
      rw [klDiv_gaussian_law continuous_normalPdf.measurable normalPdf_pos x hint]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : divergence normalPdf x = x ^ 2 / 2 := by
        unfold divergence
        have e : ∀ z : ℝ, Real.log (normalPdf z) - Real.log (normalPdf (x + z)) =
            x ^ 2 / 2 + x * z := fun z => by simp only [log_normalPdf]; ring
        simp_rw [e]
        rw [integral_add (integrable_const _) (integrable_noise_id.const_mul _),
          integral_const_mul, integral_noise_id]
        simp
      rw [hd]; nlinarith [hx.1, hx.2])
  rw [zero_add] at h
  exact h

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
