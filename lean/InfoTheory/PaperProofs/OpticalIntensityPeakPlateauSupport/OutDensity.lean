import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Mixture

/-! # The output density of an arbitrary input law -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Output density `y ↦ E φ(y - X)`. -/
def dens (P : Measure ℝ) (y : ℝ) : ℝ := ∫ x, normalPdf (y - x) ∂P

variable (P : Measure ℝ) [IsProbabilityMeasure P]

lemma dens_integrable (y : ℝ) : Integrable (fun x => normalPdf (y - x)) P := by
  refine Integrable.mono' (integrable_const peakDensity)
    (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (normalPdf_pos _).le]
  exact normalPdf_le _

lemma dens_le (y : ℝ) : dens P y ≤ peakDensity := by
  have h := integral_mono (dens_integrable P y) (integrable_const peakDensity)
    fun x => normalPdf_le (y - x)
  simpa [dens] using h

lemma dens_continuous : Continuous (dens P) := by
  refine continuous_of_dominated (bound := fun _ => peakDensity) (fun y => ?_) (fun y => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact (dens_integrable P y).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (normalPdf_pos _).le]
    exact normalPdf_le _
  · exact continuous_normalPdf.comp (continuous_id.sub continuous_const)

/-- A Gaussian lower envelope for every output density. -/
lemma dens_lower : ∃ M b : ℝ, 0 ≤ M ∧ 0 < b ∧ ∀ y, b * normalPdf (|y| + M) ≤ dens P y := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < P (Icc (-(M : ℝ)) M) := by
    by_contra hcon
    push Not at hcon
    have hu : (⋃ M : ℕ, Icc (-(M : ℝ)) M) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
    have h0 : P univ = 0 := by
      rw [← hu]
      exact measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hcon n)
    simp at h0
  refine ⟨M, P.real (Icc (-(M : ℝ)) M), by positivity,
    ENNReal.toReal_pos hM.ne' (measure_ne_top _ _), fun y => ?_⟩
  have h1 : ∫ x in Icc (-(M : ℝ)) M, normalPdf (|y| + M) ∂P ≤
      ∫ x in Icc (-(M : ℝ)) M, normalPdf (y - x) ∂P := by
    refine setIntegral_mono_on (integrable_const _).integrableOn
      (dens_integrable P y).integrableOn measurableSet_Icc fun x hx => ?_
    rw [normalPdf_formula, normalPdf_formula]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h2 : |y - x| ≤ |y| + M := (abs_sub y x).trans (by
      have : |x| ≤ M := abs_le.mpr hx
      linarith)
    have h3 : (y - x) ^ 2 ≤ (|y| + M) ^ 2 := by
      rw [← sq_abs (y - x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  rw [setIntegral_const, smul_eq_mul] at h1
  exact h1.trans (setIntegral_le_integral (dens_integrable P y)
    (ae_of_all _ fun x => (normalPdf_pos _).le))

lemma dens_pos (y : ℝ) : 0 < dens P y := by
  obtain ⟨M, b, _, hb, h⟩ := dens_lower P
  exact (mul_pos hb (normalPdf_pos _)).trans_le (h y)

/-- Quadratic growth of the log density. -/
lemma log_dens_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |Real.log (dens P y)| ≤ K + y ^ 2 := by
  obtain ⟨M, b, hM, hb, h⟩ := dens_lower P
  refine ⟨|Real.log peakDensity| + |Real.log b| + |Real.log (2 * Real.pi) / 2| + M ^ 2,
    by positivity, fun y => ?_⟩
  have h1 : Real.log (dens P y) ≤ Real.log peakDensity :=
    Real.log_le_log (dens_pos P y) (dens_le P y)
  have h2 := Real.log_le_log (mul_pos hb (normalPdf_pos _)) (h y)
  rw [Real.log_mul hb.ne' (normalPdf_pos _).ne', log_normalPdf] at h2
  have h3 : (|y| + M) ^ 2 / 2 ≤ y ^ 2 + M ^ 2 := by
    nlinarith [sq_nonneg (|y| - M), sq_abs y]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log b), le_abs_self (Real.log (2 * Real.pi) / 2),
      abs_nonneg (Real.log peakDensity)]
  · nlinarith [le_abs_self (Real.log peakDensity), abs_nonneg (Real.log b),
      abs_nonneg (Real.log (2 * Real.pi) / 2), sq_nonneg M, sq_nonneg y]

lemma log_dens_integrable (x : ℝ) :
    Integrable (fun z => Real.log (dens P (x + z))) noise := by
  obtain ⟨K, _, hK⟩ := log_dens_bound P
  refine Integrable.mono' (integrable_noise_quad (K + x ^ 2) (2 * x) 1)
    ((dens_continuous P).measurable.comp (measurable_const_add x)).log.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (hK (x + z)).trans (le_of_eq ?_)
  ring

lemma output_eq_law : output P = law (dens P) := by
  have hmp : Measurable normalPdf := continuous_normalPdf.measurable
  ext s hs
  rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, law, withDensity_apply _ hs]
  have hg : ∀ x : ℝ, channel x s = ∫⁻ y in s, ENNReal.ofReal (normalPdf (y - x)) := by
    intro x
    rw [channel_apply, gaussianReal_apply x one_ne_zero]
    refine lintegral_congr fun y => ?_
    simp [gaussianPDF, normalPdf, gaussianPDFReal]
  simp_rw [hg]
  rw [lintegral_lintegral_swap
    ((hmp.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr fun y => ?_
  rw [dens, ofReal_integral_eq_lintegral_ofReal (dens_integrable P y)
    (ae_of_all _ fun x => (normalPdf_pos _).le)]

instance law_dens_prob : IsProbabilityMeasure (law (dens P)) := by
  rw [← output_eq_law P]; infer_instance

/-- The information density `i(x; P) = D(N(x,1) ‖ output P)` as a real integral. -/
theorem klDiv_output (x : ℝ) :
    klDiv (gaussianReal x 1) (output P) = ENNReal.ofReal (divergence (dens P) x) := by
  rw [output_eq_law P]
  exact klDiv_gaussian_law (dens_continuous P).measurable (dens_pos P) x (log_dens_integrable P x)

lemma divergence_nonneg {r : ℝ → ℝ} (hr : Measurable r) (hpos : ∀ y, 0 < r y)
    [IsProbabilityMeasure (law r)] (x : ℝ)
    (hi : Integrable (fun z => Real.log (r (x + z))) noise) : 0 ≤ divergence r x := by
  have hm : Measurable fun y => ENNReal.ofReal (r y) := hr.ennreal_ofReal
  have hne : ∀ y, ENNReal.ofReal (r y) ≠ 0 := fun y => (ENNReal.ofReal_pos.mpr (hpos y)).ne'
  have hmf : Measurable fun y => r y := hr
  -- Gibbs' inequality through `log u ≤ u - 1`
  have h1 : ∀ z, 1 - r (x + z) / normalPdf z ≤
      Real.log (normalPdf z) - Real.log (r (x + z)) := by
    intro z
    have hz := normalPdf_pos z
    have hq := hpos (x + z)
    have := Real.log_le_sub_one_of_pos (div_pos hq hz)
    rw [Real.log_div hq.ne' hz.ne'] at this
    linarith
  have h2 : ∫⁻ z, ENNReal.ofReal (r (x + z) / normalPdf z) ∂noise = 1 := by
    have hn : noise = law normalPdf := by
      rw [noise, gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
    have hmp : Measurable normalPdf := continuous_normalPdf.measurable
    have hmg : Measurable fun z => ENNReal.ofReal (r (x + z) / normalPdf z) := by fun_prop
    rw [hn, law, lintegral_withDensity_eq_lintegral_mul _ hmp.ennreal_ofReal hmg]
    have h3 : ∀ z, ((fun y => ENNReal.ofReal (normalPdf y)) *
        fun z => ENNReal.ofReal (r (x + z) / normalPdf z)) z = ENNReal.ofReal (r (x + z)) := by
      intro z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (normalPdf_pos z).le, mul_div_cancel₀ _ (normalPdf_pos z).ne']
    simp_rw [h3]
    rw [lintegral_add_left_eq_self (fun y => ENNReal.ofReal (r y)) x]
    have := measure_univ (μ := law r)
    rwa [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hmq : Measurable fun z => r (x + z) / normalPdf z :=
    (hmf.comp (measurable_const_add x)).div continuous_normalPdf.measurable
  have hq0 : ∀ z, 0 ≤ r (x + z) / normalPdf z := fun z =>
    (div_pos (hpos _) (normalPdf_pos _)).le
  have hint : Integrable (fun z => r (x + z) / normalPdf z) noise := by
    refine ⟨hmq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0), h2]
    exact ENNReal.one_lt_top
  have hval : ∫ z, r (x + z) / normalPdf z ∂noise = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hq0) hmq.aestronglyMeasurable, h2]; simp
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) noise := integrable_const 1
  have h4 : ∫ z, (1 - r (x + z) / normalPdf z) ∂noise ≤ divergence r x :=
    integral_mono (hone.sub hint) (integrable_log_normalPdf.sub hi) h1
  have h5 : ∫ z, (1 - r (x + z) / normalPdf z) ∂noise = 0 := by
    rw [integral_sub hone hint, hval]; simp
  rwa [h5] at h4

lemma infoDens_nonneg (x : ℝ) : 0 ≤ divergence (dens P) x :=
  divergence_nonneg (dens_continuous P).measurable (dens_pos P) x (log_dens_integrable P x)

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
