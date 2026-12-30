import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Kkt
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.GaussianExponentialDual
import Mathlib.Analysis.Calculus.MeanValue

/-! # Shifted-exponential dual tail lemma and quadratic grid envelope (Proposition 2)

This module proves Proposition 2 of the manuscript:
1. Mixing any input law `P` on `[0, x₀]` with a shifted exponential `x₀ + Exp(μ)` produces an
   output density `r` bounded below by `η r_e`, giving an explicit linear-in-`x` dual tail bound
   for `x ≥ x₀ + μ + t₀` and reducing the unbounded Model A dual supremum to `[0, X₁]`.
2. For every probability measure `Q` on `ℝ`, `x ↦ x²/2 - divergence (dens Q) x` is convex on `ℝ`,
   so `f(x) := divergence (dens Q) x - l * x` satisfies the two-sided quadratic envelope
   `f(x_i + t) ≤ min (Q₁ t) (Q₂ t)` on every cell `[x_i, x_i + h]`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

private lemma continuous_normalCdf' : Continuous normalCdf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_normalCdf x).continuousAt

private lemma tendsto_normalCdf_atTop' : Tendsto normalCdf atTop (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun (x : ℝ) (t : ℝ) => (Iic x).indicator normalPdf t)
    (f := normalPdf) (bound := normalPdf) (l := atTop)
    (Eventually.of_forall fun x =>
      (continuous_normalPdf.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun x => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => (normalPdf_pos _).le) _)]
      exact Set.indicator_le_self' (fun _ _ => (normalPdf_pos _).le) _)
    integrable_normalPdf
    (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t] with x hx
      rw [Set.indicator_of_mem (show t ∈ Iic x from hx)]))
  rw [integral_normalPdf] at h
  exact h.congr fun x => by unfold normalCdf; rw [integral_indicator measurableSet_Iic]

private lemma tendsto_normalCdf_atBot' : Tendsto normalCdf atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun (x : ℝ) (t : ℝ) => (Iic x).indicator normalPdf t)
    (f := fun _ => (0 : ℝ)) (bound := normalPdf) (l := atBot)
    (Eventually.of_forall fun x =>
      (continuous_normalPdf.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun x => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => (normalPdf_pos _).le) _)]
      exact Set.indicator_le_self' (fun _ _ => (normalPdf_pos _).le) _)
    integrable_normalPdf
    (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot t] with x hx
      rw [Set.indicator_of_notMem (show t ∉ Iic x from not_le.mpr hx)]))
  rw [integral_zero] at h
  exact h.congr fun x => by unfold normalCdf; rw [integral_indicator measurableSet_Iic]

lemma integral_noise_sq : ∫ z : ℝ, z ^ 2 ∂noise = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [noise, integral_id_gaussianReal] using h

private lemma integral_log_normalPdf_eq :
    ∫ z, Real.log (normalPdf z) ∂noise = -normalEntropy := by
  have h : (fun z => Real.log (normalPdf z)) =
      fun z : ℝ => -(Real.log (2 * Real.pi) / 2) - (1 / 2) * z ^ 2 := by
    ext z; rw [log_normalPdf]; ring
  rw [h, integral_sub (integrable_const _) (integrable_noise_sq.const_mul (1 / 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_noise_sq]
  unfold normalEntropy; ring

lemma divergence_eq_neg_normalEntropy {r : ℝ → ℝ} {x : ℝ}
    (hr : Integrable (fun z => Real.log (r (x + z))) noise) :
    divergence r x = -normalEntropy - ∫ z, Real.log (r (x + z)) ∂noise := by
  unfold divergence
  rw [integral_sub integrable_log_normalPdf hr, integral_log_normalPdf_eq]

/-- Shifted exponential probability measure `x₀ + Exp(μ)` on `[x₀, ∞)`. -/
def shiftedExp (x₀ μ : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0))

lemma shiftedExp_pdf_nonneg {x₀ μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    0 ≤ (if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0) := by
  split_ifs
  · positivity
  · exact le_rfl

lemma integrableOn_shiftedExp_pdf (x₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => μ * Real.exp (-μ * (t - x₀))) (Ioi x₀) := by
  have h1 : IntegrableOn (fun t => μ * Real.exp (μ * x₀) * Real.exp (-μ * t)) (Ioi x₀) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hμ) x₀).const_mul (μ * Real.exp (μ * x₀))
  refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_shiftedExp_pdf (x₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in Ioi x₀, μ * Real.exp (-μ * (t - x₀)) = 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-μ * (s - x₀)))
      (μ * Real.exp (-μ * (t - x₀))) t := fun t => by
    have h1 : HasDerivAt (fun s => -μ * (s - x₀)) (-μ) t := by
      simpa using ((hasDerivAt_id' t).sub_const x₀).const_mul (-μ)
    have h2 := (h1.exp).neg
    convert h2 using 1; ring
  have hlim : Tendsto (fun t => -Real.exp (-μ * (t - x₀))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -μ * (t - x₀)) atTop atBot := by
      have ht : Tendsto (fun t : ℝ => t - x₀) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact ht.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    (integrableOn_shiftedExp_pdf x₀ hμ) hlim
  simp only [sub_self, mul_zero, Real.exp_zero, zero_sub, neg_neg] at h
  exact h

lemma isProbabilityMeasure_shiftedExp (x₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsProbabilityMeasure (shiftedExp x₀ μ) := by
  constructor
  rw [shiftedExp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfn : (fun t => if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0) =
      (Ici x₀).indicator (fun t => μ * Real.exp (-μ * (t - x₀))) := by
    ext t; by_cases h : x₀ ≤ t <;> simp [Set.indicator, h]
  have h0 : IntegrableOn (fun t => μ * Real.exp (-μ * (t - x₀))) (Ici x₀) :=
    (integrableOn_shiftedExp_pdf x₀ hμ).congr_set_ae Ioi_ae_eq_Ici.symm
  have hint : Integrable (fun t => if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0) volume := by
    rw [hfn]; exact h0.integrable_indicator measurableSet_Ici
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (shiftedExp_pdf_nonneg hμ)),
    hfn, integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_shiftedExp_pdf x₀ hμ, ENNReal.ofReal_one]

/-- Output density of `x₀ + Exp(μ)`: the exponentially modified Gaussian density. -/
lemma dens_shiftedExp (x₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    dens (shiftedExp x₀ μ) y =
      μ * Real.exp (-μ * (y - x₀) + μ ^ 2 / 2) * normalCdf (y - x₀ - μ) := by
  unfold dens shiftedExp
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.ite measurableSet_Ici
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub measurable_const))))
      measurable_const
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun t => (ENNReal.ofReal (if x₀ ≤ t then μ * Real.exp (-μ * (t - x₀)) else 0)).toReal •
      normalPdf (y - t)) =
      (Ici x₀).indicator (fun t => μ * Real.exp (-μ * (y - x₀) + μ ^ 2 / 2) *
        normalPdf (t - (y - μ))) := by
    ext t
    rw [ENNReal.toReal_ofReal (shiftedExp_pdf_nonneg hμ t), smul_eq_mul]
    by_cases ht : x₀ ≤ t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (show t ∈ Ici x₀ from ht)]
      rw [normalPdf_formula, normalPdf_formula]
      have hexp : Real.exp (-μ * (t - x₀)) * Real.exp (-(1 / 2) * (y - t) ^ 2) =
          Real.exp (-μ * (y - x₀) + μ ^ 2 / 2) * Real.exp (-(1 / 2) * (t - (y - μ)) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc μ * Real.exp (-μ * (t - x₀)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (y - t) ^ 2))
          = μ * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-μ * (t - x₀)) * Real.exp (-(1 / 2) * (y - t) ^ 2)) := by ring
        _ = μ * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-μ * (y - x₀) + μ ^ 2 / 2) * Real.exp (-(1 / 2) * (t - (y - μ)) ^ 2)) := by rw [hexp]
        _ = μ * Real.exp (-μ * (y - x₀) + μ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (t - (y - μ)) ^ 2)) := by ring
    · simp only [ht, ↓reduceIte, zero_mul,
        Set.indicator_of_notMem (show t ∉ Ici x₀ from ht)]
  rw [hrew, integral_indicator measurableSet_Ici, integral_const_mul]
  congr 1
  unfold normalCdf
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic]
  have hsub := integral_add_right_eq_self (μ := volume)
    (fun t => (Ici x₀).indicator (fun s => normalPdf (s - (y - μ))) t) (y - μ)
  rw [← hsub]
  have hneg := integral_neg_eq_self (fun u => (Ici x₀).indicator (fun s => normalPdf (s - (y - μ))) (u + (y - μ))) volume
  rw [← hneg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases hu : u ≤ y - x₀ - μ
  · have h1 : -u + (y - μ) ∈ Ici x₀ := by show x₀ ≤ -u + (y - μ); linarith
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show u ∈ Iic (y - x₀ - μ) from hu),
      add_sub_cancel_right, normalPdf_neg]
  · have h1 : -u + (y - μ) ∉ Ici x₀ := by show ¬ (x₀ ≤ -u + (y - μ)); linarith
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show u ∉ Iic (y - x₀ - μ) from hu)]

/-- The tail penalty function `ψ(t) := E[-ln Φ(t + Z)]` for `Z ~ N(0, 1)`. -/
def tailPsi (t : ℝ) : ℝ := ∫ z, -Real.log (normalCdf (t + z)) ∂noise

lemma neg_log_normalCdf_le (u : ℝ) :
    -Real.log (normalCdf u) ≤ -Real.log peakDensity + (|u| + 1) ^ 2 / 2 := by
  have hlow : normalPdf (|u| + 1) ≤ normalCdf u := by
    unfold normalCdf
    have hsub : Icc (u - 1) u ⊆ Iic u := fun s hs => hs.2
    have h1 : ∫ _ in Icc (u - 1) u, normalPdf (|u| + 1) ≤ ∫ s in Icc (u - 1) u, normalPdf s := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        integrable_normalPdf.integrableOn measurableSet_Icc fun s hs => ?_
      rw [normalPdf_formula, normalPdf_formula]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have habs : |s| ≤ |u| + 1 := by
        rw [abs_le]
        have hu1 := neg_abs_le u
        have hu2 := le_abs_self u
        constructor <;> linarith [hs.1, hs.2]
      have hsq : s ^ 2 ≤ (|u| + 1) ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      show u - (u - 1) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at h1
    exact h1.trans (setIntegral_mono_set integrable_normalPdf.integrableOn
      (ae_of_all _ fun s => (normalPdf_pos s).le) (Eventually.of_forall hsub))
  have hlog := Real.log_le_log (normalPdf_pos _) hlow
  rw [log_normalPdf] at hlog
  have hpk : Real.log peakDensity = -Real.log (2 * Real.pi) / 2 := by
    unfold peakDensity
    rw [Real.log_inv, Real.log_sqrt (by positivity)]; ring
  linarith

lemma integrable_neg_log_normalCdf (t : ℝ) :
    Integrable (fun z => -Real.log (normalCdf (t + z))) noise := by
  have hK : ∀ z : ℝ, |-Real.log (normalCdf (t + z))| ≤
      (-Real.log peakDensity + (|t| + 1) ^ 2) + 0 * z + 1 * z ^ 2 := by
    intro z
    have hnn : 0 ≤ -Real.log (normalCdf (t + z)) :=
      neg_nonneg.mpr (Real.log_nonpos (normalCdf_pos _).le (normalCdf_le_one _))
    rw [abs_of_nonneg hnn]
    have h1 := neg_log_normalCdf_le (t + z)
    have h2 : (|t + z| + 1) ^ 2 / 2 ≤ (|t| + 1) ^ 2 + z ^ 2 := by
      have ha : |t + z| + 1 ≤ (|t| + 1) + |z| := by linarith [abs_add_le t z]
      have hb : (|t + z| + 1) ^ 2 ≤ ((|t| + 1) + |z|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha 2
      nlinarith [sq_nonneg ((|t| + 1) - |z|), sq_abs z]
    linarith
  refine Integrable.mono' (integrable_noise_quad (-Real.log peakDensity + (|t| + 1) ^ 2) 0 1)
    ((continuous_normalCdf'.comp (continuous_const.add continuous_id)).log
      (fun z => (normalCdf_pos _).ne')).neg.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK z)

lemma tailPsi_antitone : Antitone tailPsi := by
  intro t₁ t₂ hle
  refine integral_mono (integrable_neg_log_normalCdf t₂) (integrable_neg_log_normalCdf t₁) fun z => ?_
  have hmono : Monotone normalCdf := monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_normalCdf x).differentiableAt)
    (fun x => by rw [(hasDerivAt_normalCdf x).deriv]; exact (normalPdf_pos x).le)
  exact neg_le_neg (Real.log_le_log (normalCdf_pos _) (hmono (by linarith)))

/-- `ψ(0) = E[-ln Φ(Z)] = 1`. -/
theorem tailPsi_zero : tailPsi 0 = 1 := by
  unfold tailPsi
  simp only [zero_add]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hint : Integrable (fun z => -Real.log (normalCdf z) * normalPdf z) volume := by
    have h := integrable_neg_log_normalCdf 0
    simp only [zero_add] at h
    rw [show noise = volume.withDensity (fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z)) from by
      unfold noise; rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl] at h
    rw [integrable_withDensity_iff (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    exact h.congr (ae_of_all _ fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_pos 0 1 z one_ne_zero).le]; rfl)
  have hd : ∀ z : ℝ, HasDerivAt (fun s => normalCdf s * (1 - Real.log (normalCdf s)))
      (-Real.log (normalCdf z) * normalPdf z) z := fun z => by
    have h1 := hasDerivAt_normalCdf z
    have h2 : HasDerivAt (fun s => 1 - Real.log (normalCdf s))
        (-(normalPdf z / normalCdf z)) z := by
      have hsub := (hasDerivAt_const z (1 : ℝ)).sub (h1.log (normalCdf_pos z).ne')
      convert hsub using 1; ring
    have h3 := h1.mul h2
    convert h3 using 1
    field_simp [(normalCdf_pos z).ne']; ring
  have htop : Tendsto (fun z => normalCdf z * (1 - Real.log (normalCdf z))) atTop (𝓝 1) := by
    have h1 : Tendsto normalCdf atTop (𝓝 1) := tendsto_normalCdf_atTop'
    have h2 : Tendsto (fun z => 1 - Real.log (normalCdf z)) atTop (𝓝 (1 - Real.log 1)) :=
      tendsto_const_nhds.sub ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
    simpa [Real.log_one] using h1.mul h2
  have hbot : Tendsto (fun z => normalCdf z * (1 - Real.log (normalCdf z))) atBot (𝓝 0) := by
    have h1 : Tendsto normalCdf atBot (𝓝 0) := tendsto_normalCdf_atBot'
    have h2 : Tendsto (fun u : ℝ => u * (1 - Real.log u)) (𝓝 0) (𝓝 0) := by
      have hmul := Real.continuous_mul_log.tendsto 0
      simp only [zero_mul] at hmul
      have hsub := tendsto_id.sub hmul
      simp only [id, sub_zero] at hsub
      exact hsub.congr fun u => by ring
    exact h2.comp h1
  have h := integral_of_hasDerivAt_of_tendsto hd hint hbot htop
  rw [sub_zero] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => by simp only [normalPdf, smul_eq_mul, mul_comm])

/-- **Proposition 2(1) (Shifted-exponential dual tail bound and finite-interval reduction).** -/
theorem tail_lemma_bound {P : Measure ℝ} [IsProbabilityMeasure P]
    {x₀ μ η l t₀ : ℝ} (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η < 1) (hμl : μ < l) :
    let Q := share η P (shiftedExp x₀ μ)
    let rhs := fun x : ℝ => -Real.log η - normalEntropy - Real.log μ - μ ^ 2 / 2 +
      tailPsi t₀ + μ * (x - x₀) - l * x
    (∀ x ≥ x₀ + μ + t₀, divergence (dens Q) x - l * x ≤ rhs x) ∧
    StrictAnti rhs ∧
    (∀ X₁ ≥ x₀ + μ + t₀, ∀ M : ℝ, 0 ≤ max M (rhs X₁) →
      (∀ x ∈ Icc 0 X₁, divergence (dens Q) x - l * x ≤ M) →
      ∀ m : ℝ, capMean m ≤ ENNReal.ofReal (max M (rhs X₁) + l * m)) := by
  intro Q rhs
  have : IsProbabilityMeasure (shiftedExp x₀ μ) := isProbabilityMeasure_shiftedExp x₀ hμ
  have : IsProbabilityMeasure Q := share_prob hη0.le hη1.le
  have hbound : ∀ x ≥ x₀ + μ + t₀, divergence (dens Q) x - l * x ≤ rhs x := by
    intro x hx
    rw [divergence_eq_neg_normalEntropy (log_dens_integrable Q x)]
    have hlow : ∀ z : ℝ, η * (μ * Real.exp (-μ * (x + z - x₀) + μ ^ 2 / 2) *
        normalCdf (x + z - x₀ - μ)) ≤ dens Q (x + z) := fun z => by
      rw [share_dens hη0.le hη1.le, dens_shiftedExp x₀ hμ]
      have hnn : 0 ≤ (1 - η) * dens P (x + z) := mul_nonneg (by linarith) (dens_pos P _).le
      linarith
    have hlog_ge : ∀ z : ℝ, Real.log η + Real.log μ + (-μ * (x + z - x₀) + μ ^ 2 / 2) +
        Real.log (normalCdf (x + z - x₀ - μ)) ≤ Real.log (dens Q (x + z)) := fun z => by
      have hpos : 0 < η * (μ * Real.exp (-μ * (x + z - x₀) + μ ^ 2 / 2) *
          normalCdf (x + z - x₀ - μ)) :=
        mul_pos hη0 (mul_pos (mul_pos hμ (Real.exp_pos _)) (normalCdf_pos _))
      have h1 := Real.log_le_log hpos (hlow z)
      rw [Real.log_mul hη0.ne' (mul_pos (mul_pos hμ (Real.exp_pos _)) (normalCdf_pos _)).ne',
        Real.log_mul (mul_pos hμ (Real.exp_pos _)).ne' (normalCdf_pos _).ne',
        Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hint_lhs : Integrable (fun z => Real.log η + Real.log μ + (-μ * (x + z - x₀) + μ ^ 2 / 2) +
        Real.log (normalCdf (x + z - x₀ - μ))) noise := by
      have h1 : Integrable (fun z => Real.log η + Real.log μ + (-μ * (x - x₀) + μ ^ 2 / 2) + (-μ) * z) noise :=
        (integrable_const _).add (integrable_noise_id.const_mul (-μ))
      have h2 : Integrable (fun z => Real.log (normalCdf ((x - x₀ - μ) + z))) noise := by
        simpa using (integrable_neg_log_normalCdf (x - x₀ - μ)).neg
      exact (h1.add h2).congr (ae_of_all _ fun z => by
        simp only [Pi.add_apply]
        rw [show x + z - x₀ - μ = (x - x₀ - μ) + z by ring]; ring)
    have hint_le := integral_mono hint_lhs (log_dens_integrable Q x) hlog_ge
    have hcalc : ∫ z, (Real.log η + Real.log μ + (-μ * (x + z - x₀) + μ ^ 2 / 2) +
        Real.log (normalCdf (x + z - x₀ - μ))) ∂noise =
        Real.log η + Real.log μ + (-μ * (x - x₀) + μ ^ 2 / 2) - tailPsi (x - x₀ - μ) := by
      have heq : (fun z => Real.log η + Real.log μ + (-μ * (x + z - x₀) + μ ^ 2 / 2) +
          Real.log (normalCdf (x + z - x₀ - μ))) =
          fun z => (Real.log η + Real.log μ + (-μ * (x - x₀) + μ ^ 2 / 2) + (-μ) * z) +
            (-(-Real.log (normalCdf ((x - x₀ - μ) + z)))) := by
        ext z; rw [neg_neg, show x + z - x₀ - μ = (x - x₀ - μ) + z by ring]; ring
      rw [heq, integral_add (f := fun z => Real.log η + Real.log μ + (-μ * (x - x₀) + μ ^ 2 / 2) + (-μ) * z)
          (g := fun z => -(-Real.log (normalCdf ((x - x₀ - μ) + z))))
          ((integrable_const _).add (integrable_noise_id.const_mul (-μ)))
          (integrable_neg_log_normalCdf (x - x₀ - μ)).neg,
        integral_add (f := fun _ => Real.log η + Real.log μ + (-μ * (x - x₀) + μ ^ 2 / 2))
          (g := fun z => (-μ) * z) (integrable_const _) (integrable_noise_id.const_mul (-μ)),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_noise_id, mul_zero,
        add_zero, integral_neg]
      unfold tailPsi; ring
    rw [hcalc] at hint_le
    have hpsi : tailPsi (x - x₀ - μ) ≤ tailPsi t₀ := tailPsi_antitone (by linarith)
    simp only [rhs]
    linarith
  have hanti : StrictAnti rhs := by
    intro a b hab
    simp only [rhs]
    nlinarith
  refine ⟨hbound, hanti, fun X₁ hX₁ M hM0 hM m => ?_⟩
  refine capacityOn_le_of_affine subset_rfl hM0 (by linarith : 0 ≤ l) (output Q) fun x hx => ?_
  rw [klDiv_output Q x]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total x X₁ with hx1 | hx1
  · have := hM x ⟨hx, hx1⟩
    linarith [le_max_left M (rhs X₁)]
  · have h1 := hbound x (hX₁.trans hx1)
    have h2 : rhs x ≤ rhs X₁ := hanti.antitone hx1
    linarith [le_max_right M (rhs X₁)]

/-- For any probability measure `Q` on `ℝ`, `y ↦ log (dens Q y) + y² / 2` is convex on `ℝ`. -/
lemma convexOn_log_dens_add_sq (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ConvexOn ℝ univ (fun y => Real.log (dens Q y) + y ^ 2 / 2) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
  have hrew : ∀ y : ℝ, dens Q y * Real.exp (y ^ 2 / 2) =
      peakDensity * ∫ t, Real.exp (y * t - t ^ 2 / 2) ∂Q := fun y => by
    unfold dens
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [normalPdf_formula]
    have hpk : (Real.sqrt (2 * Real.pi))⁻¹ = peakDensity := rfl
    rw [hpk, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_e : ∀ y : ℝ, Integrable (fun t => Real.exp (y * t - t ^ 2 / 2)) Q := fun y => by
    have h := (dens_integrable Q y).mul_const (Real.exp (y ^ 2 / 2) / peakDensity)
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [normalPdf_formula]
    have hpk : (Real.sqrt (2 * Real.pi))⁻¹ = peakDensity := rfl
    rw [hpk]
    have hpk0 : peakDensity ≠ 0 := peakDensity_pos.ne'
    have hexp : Real.exp (-(1 / 2) * (y - t) ^ 2) * Real.exp (y ^ 2 / 2) =
        Real.exp (y * t - t ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc peakDensity * Real.exp (-(1 / 2) * (y - t) ^ 2) * (Real.exp (y ^ 2 / 2) / peakDensity)
        = Real.exp (-(1 / 2) * (y - t) ^ 2) * Real.exp (y ^ 2 / 2) := by field_simp [hpk0]
      _ = Real.exp (y * t - t ^ 2 / 2) := hexp
  have hlog_eq : ∀ y : ℝ, Real.log (dens Q y) + y ^ 2 / 2 =
      Real.log peakDensity + Real.log (∫ t, Real.exp (y * t - t ^ 2 / 2) ∂Q) := fun y => by
    have hpos_int : 0 < ∫ t, Real.exp (y * t - t ^ 2 / 2) ∂Q := by
      have h1 : 0 < dens Q y * Real.exp (y ^ 2 / 2) := mul_pos (dens_pos Q y) (Real.exp_pos _)
      rw [hrew y] at h1
      exact (mul_pos_iff_of_pos_left peakDensity_pos).mp h1
    have h1 := congrArg Real.log (hrew y)
    rw [Real.log_mul (dens_pos Q y).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul peakDensity_pos.ne' hpos_int.ne'] at h1
    exact h1
  simp only [smul_eq_mul]
  rw [hlog_eq (a * y₁ + b * y₂), hlog_eq y₁, hlog_eq y₂]
  suffices h : Real.log (∫ t, Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) ∂Q) ≤
      a * Real.log (∫ t, Real.exp (y₁ * t - t ^ 2 / 2) ∂Q) +
      b * Real.log (∫ t, Real.exp (y₂ * t - t ^ 2 / 2) ∂Q) by
    have hpk : a * Real.log peakDensity + b * Real.log peakDensity = Real.log peakDensity := by
      rw [← add_mul, hab, one_mul]
    linarith
  set I₁ := ∫ t, Real.exp (y₁ * t - t ^ 2 / 2) ∂Q
  set I₂ := ∫ t, Real.exp (y₂ * t - t ^ 2 / 2) ∂Q
  have hI₁ : 0 < I₁ := by
    have h1 : 0 < dens Q y₁ * Real.exp (y₁ ^ 2 / 2) := mul_pos (dens_pos Q y₁) (Real.exp_pos _)
    rw [hrew y₁] at h1; exact (mul_pos_iff_of_pos_left peakDensity_pos).mp h1
  have hI₂ : 0 < I₂ := by
    have h1 : 0 < dens Q y₂ * Real.exp (y₂ ^ 2 / 2) := mul_pos (dens_pos Q y₂) (Real.exp_pos _)
    rw [hrew y₂] at h1; exact (mul_pos_iff_of_pos_left peakDensity_pos).mp h1
  have hI12 : 0 < ∫ t, Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) ∂Q := by
    have h1 : 0 < dens Q (a * y₁ + b * y₂) * Real.exp ((a * y₁ + b * y₂) ^ 2 / 2) :=
      mul_pos (dens_pos Q _) (Real.exp_pos _)
    rw [hrew] at h1; exact (mul_pos_iff_of_pos_left peakDensity_pos).mp h1
  have hpt : ∀ t : ℝ, Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) / (I₁ ^ a * I₂ ^ b) ≤
      a * (Real.exp (y₁ * t - t ^ 2 / 2) / I₁) + b * (Real.exp (y₂ * t - t ^ 2 / 2) / I₂) := fun t => by
    set u := Real.exp (y₁ * t - t ^ 2 / 2) / I₁
    set v := Real.exp (y₂ * t - t ^ 2 / 2) / I₂
    have hu : 0 < u := div_pos (Real.exp_pos _) hI₁
    have hv : 0 < v := div_pos (Real.exp_pos _) hI₂
    have hpow : Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) / (I₁ ^ a * I₂ ^ b) =
        u ^ a * v ^ b := by
      have hexp1 : Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) =
          Real.exp (y₁ * t - t ^ 2 / 2) ^ a * Real.exp (y₂ * t - t ^ 2 / 2) ^ b := by
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1; nlinarith
      rw [hexp1, Real.div_rpow (Real.exp_pos _).le hI₁.le,
        Real.div_rpow (Real.exp_pos _).le hI₂.le, div_mul_div_comm]
    rw [hpow]
    have hconv := convexOn_exp.2 (mem_univ (Real.log u)) (mem_univ (Real.log v)) ha hb hab
    simp only [smul_eq_mul, Real.exp_log hu, Real.exp_log hv] at hconv
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, ← Real.exp_add]
    have hcomm : Real.log u * a + Real.log v * b = a * Real.log u + b * Real.log v := by ring
    rwa [hcomm]
  have hint_l : Integrable (fun t => Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) / (I₁ ^ a * I₂ ^ b)) Q :=
    (hint_e _).div_const _
  have hint_r : Integrable (fun t => a * (Real.exp (y₁ * t - t ^ 2 / 2) / I₁) +
      b * (Real.exp (y₂ * t - t ^ 2 / 2) / I₂)) Q :=
    (((hint_e y₁).div_const I₁).const_mul a).add (((hint_e y₂).div_const I₂).const_mul b)
  have hmono := integral_mono hint_l hint_r hpt
  rw [integral_div, integral_add (((hint_e y₁).div_const I₁).const_mul a)
    (((hint_e y₂).div_const I₂).const_mul b), integral_const_mul, integral_const_mul,
    integral_div, integral_div, div_self hI₁.ne', div_self hI₂.ne', mul_one, mul_one, hab] at hmono
  have hle : ∫ t, Real.exp ((a * y₁ + b * y₂) * t - t ^ 2 / 2) ∂Q ≤ I₁ ^ a * I₂ ^ b := by
    have hpos_d : 0 < I₁ ^ a * I₂ ^ b := mul_pos (Real.rpow_pos_of_pos hI₁ a) (Real.rpow_pos_of_pos hI₂ b)
    exact (div_le_one hpos_d).mp hmono
  have hlog := Real.log_le_log hI12 hle
  rw [Real.log_mul (Real.rpow_pos_of_pos hI₁ a).ne' (Real.rpow_pos_of_pos hI₂ b).ne',
    Real.log_rpow hI₁, Real.log_rpow hI₂] at hlog
  exact hlog

/-- For any probability measure `Q` on `ℝ` and any `l : ℝ`,
`x ↦ x²/2 - (divergence (dens Q) x - l * x)` is convex on `ℝ`. -/
theorem convexOn_half_sq_sub_dual (Q : Measure ℝ) [IsProbabilityMeasure Q] (l : ℝ) :
    ConvexOn ℝ univ (fun x => x ^ 2 / 2 - (divergence (dens Q) x - l * x)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
  have hrew : ∀ x : ℝ, x ^ 2 / 2 - (divergence (dens Q) x - l * x) =
      (normalEntropy - 1 / 2) + l * x +
      ∫ z, (Real.log (dens Q (x + z)) + (x + z) ^ 2 / 2) ∂noise := fun x => by
    rw [divergence_eq_neg_normalEntropy (log_dens_integrable Q x)]
    have hsq : Integrable (fun z => (x + z) ^ 2 / 2) noise := by
      have h := integrable_noise_quad (x ^ 2 / 2) x (1 / 2)
      exact h.congr (ae_of_all _ fun z => by ring)
    rw [integral_add (log_dens_integrable Q x) hsq]
    have hsq_val : ∫ z, (x + z) ^ 2 / 2 ∂noise = x ^ 2 / 2 + 1 / 2 := by
      have heq : (fun z => (x + z) ^ 2 / 2) = fun z => (x ^ 2 / 2 + x * z) + (1 / 2) * z ^ 2 := by
        ext z; ring
      rw [heq, integral_add (f := fun z => x ^ 2 / 2 + x * z) (g := fun z => (1 / 2) * z ^ 2)
          ((integrable_const _).add (integrable_noise_id.const_mul x))
          (integrable_noise_sq.const_mul (1 / 2)),
        integral_add (f := fun _ => x ^ 2 / 2) (g := fun z => x * z)
          (integrable_const _) (integrable_noise_id.const_mul x),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_noise_id,
        integral_const_mul, integral_noise_sq]
      ring
    rw [hsq_val]; ring
  simp only [smul_eq_mul]
  rw [hrew (a * x₁ + b * x₂), hrew x₁, hrew x₂]
  have hpt : ∀ z : ℝ, Real.log (dens Q (a * x₁ + b * x₂ + z)) + (a * x₁ + b * x₂ + z) ^ 2 / 2 ≤
      a * (Real.log (dens Q (x₁ + z)) + (x₁ + z) ^ 2 / 2) +
      b * (Real.log (dens Q (x₂ + z)) + (x₂ + z) ^ 2 / 2) := fun z => by
    have hcomb : a * x₁ + b * x₂ + z = a * (x₁ + z) + b * (x₂ + z) := by
      have : a * z + b * z = z := by rw [← add_mul, hab, one_mul]
      linarith
    rw [hcomb]
    simpa [smul_eq_mul] using (convexOn_log_dens_add_sq Q).2
      (mem_univ (x₁ + z)) (mem_univ (x₂ + z)) ha hb hab
  have hint_g : ∀ x : ℝ, Integrable (fun z => Real.log (dens Q (x + z)) + (x + z) ^ 2 / 2) noise := fun x =>
    (log_dens_integrable Q x).add ((integrable_noise_quad (x ^ 2 / 2) x (1 / 2)).congr
      (ae_of_all _ fun z => by ring))
  have hmono := integral_mono (hint_g (a * x₁ + b * x₂))
    (((hint_g x₁).const_mul a).add ((hint_g x₂).const_mul b)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (f := fun z => a * (Real.log (dens Q (x₁ + z)) + (x₁ + z) ^ 2 / 2))
      (g := fun z => b * (Real.log (dens Q (x₂ + z)) + (x₂ + z) ^ 2 / 2))
      ((hint_g x₁).const_mul a) ((hint_g x₂).const_mul b),
    integral_const_mul, integral_const_mul] at hmono
  have hne : a * (normalEntropy - 1 / 2) + b * (normalEntropy - 1 / 2) = normalEntropy - 1 / 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_subgrad_le {g : ℝ → ℝ} {a g' : ℝ}
    (hg : ConvexOn ℝ univ g) (hda : HasDerivAt g g' a) (b : ℝ) :
    g a + g' * (b - a) ≤ g b := by
  rcases eq_or_ne b a with rfl | hne
  · simp
  · have hsec : ∀ u ∈ Ioo (0 : ℝ) 1, (g (a + u * (b - a)) - g a) / u ≤ g b - g a := by
      intro u hu
      have hc := hg.2 (mem_univ a) (mem_univ b) (show 0 ≤ 1 - u by linarith [hu.2]) hu.1.le (by ring)
      simp only [smul_eq_mul] at hc
      rw [show (1 - u) * a + u * b = a + u * (b - a) by ring] at hc
      rw [div_le_iff₀ hu.1]; linarith
    have htend : Tendsto (fun u : ℝ => (g (a + u * (b - a)) - g a) / u) (𝓝[>] 0) (𝓝 (g' * (b - a))) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hne
      have hslope0 : Tendsto (fun t : ℝ => t⁻¹ • (g (a + t) - g a)) (𝓝[≠] 0) (𝓝 g') :=
        hasDerivAt_iff_tendsto_slope_zero.mp hda
      have hmap : Tendsto (fun u : ℝ => u * (b - a)) (𝓝[>] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : (0 : ℝ) < u) =>
          mul_ne_zero hu.ne' hba⟩
        have hc : Continuous (fun u : ℝ => u * (b - a)) := continuous_id.mul continuous_const
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (0 : ℝ)))
      have hcomp := (hslope0.comp hmap).mul_const (b - a)
      refine hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : (0 : ℝ) < u) => ?_)
      simp only [Function.comp_apply, smul_eq_mul]
      field_simp [hu.ne', hba]
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), (g (a + u * (b - a)) - g a) / u ≤ g b - g a :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsec
    have hlim := le_of_tendsto htend hev
    linarith

/-- **Proposition 2(2) (Two-sided quadratic cell envelope and affine crossing maximum).** -/
theorem quad_envelope_cell {f : ℝ → ℝ} {x₀ h f'₀ f'₁ : ℝ} (hh : 0 < h)
    (hconv : ConvexOn ℝ univ (fun x => x ^ 2 / 2 - f x))
    (hd₀ : HasDerivAt f f'₀ x₀) (hd₁ : HasDerivAt f f'₁ (x₀ + h)) :
    let Q₁ := fun t : ℝ => f x₀ + f'₀ * t + t ^ 2 / 2
    let Q₂ := fun t : ℝ => f (x₀ + h) - f'₁ * (h - t) + (h - t) ^ 2 / 2
    (∀ t ∈ Icc 0 h, f (x₀ + t) ≤ min (Q₁ t) (Q₂ t)) ∧
    (∀ t ∈ Icc 0 h, min (Q₁ t) (Q₂ t) ≤
      if f'₀ + h - f'₁ = 0 then max (Q₁ 0) (Q₁ h)
      else
        let tstar := (f (x₀ + h) - f'₁ * h + h ^ 2 / 2 - f x₀) / (f'₀ + h - f'₁)
        if tstar ∈ Ioo 0 h then max (max (Q₁ 0) (Q₂ h)) (Q₁ tstar)
        else max (Q₁ 0) (Q₂ h)) := by
  intro Q₁ Q₂
  have hd_g0 : HasDerivAt (fun x => x ^ 2 / 2 - f x) (x₀ - f'₀) x₀ := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x₀ x₀ := by
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using ((hasDerivAt_pow 2 x₀).div_const 2)
    exact hsq.sub hd₀
  have hd_g1 : HasDerivAt (fun x => x ^ 2 / 2 - f x) (x₀ + h - f'₁) (x₀ + h) := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (x₀ + h) (x₀ + h) := by
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using ((hasDerivAt_pow 2 (x₀ + h)).div_const 2)
    exact hsq.sub hd₁
  have henv : ∀ t ∈ Icc 0 h, f (x₀ + t) ≤ min (Q₁ t) (Q₂ t) := by
    intro t _
    rw [le_min_iff]
    constructor
    · have h1 := convex_subgrad_le hconv hd_g0 (x₀ + t)
      simp only [Q₁]; linarith
    · have h2 := convex_subgrad_le hconv hd_g1 (x₀ + t)
      simp only [Q₂]; linarith
  refine ⟨henv, fun t ht => ?_⟩
  have hQ₁_conv : ConvexOn ℝ univ Q₁ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [Q₁, smul_eq_mul]
    have hsq : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      have : a * u ^ 2 + b * v ^ 2 = (a + b) * (a * u ^ 2 + b * v ^ 2) := by rw [hab, one_mul]
      linarith [show (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 by ring]
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hfx : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
    linarith
  have hQ₂_conv : ConvexOn ℝ univ Q₂ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [Q₂, smul_eq_mul]
    have h1 : h - (a * u + b * v) = a * (h - u) + b * (h - v) := by
      have : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
      linarith
    rw [h1]
    have hsq : a * (h - u) ^ 2 + b * (h - v) ^ 2 - (a * (h - u) + b * (h - v)) ^ 2 =
        a * b * ((h - u) - (h - v)) ^ 2 := by
      have : a * (h - u) ^ 2 + b * (h - v) ^ 2 = (a + b) * (a * (h - u) ^ 2 + b * (h - v) ^ 2) := by
        rw [hab, one_mul]
      linarith [show (a + b) * (a * (h - u) ^ 2 + b * (h - v) ^ 2) - (a * (h - u) + b * (h - v)) ^ 2 =
        a * b * ((h - u) - (h - v)) ^ 2 by ring]
    have hnn : 0 ≤ a * b * ((h - u) - (h - v)) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hfx : a * f (x₀ + h) + b * f (x₀ + h) = f (x₀ + h) := by rw [← add_mul, hab, one_mul]
    linarith
  have hconv_max : ∀ {q : ℝ → ℝ} {a b u : ℝ}, ConvexOn ℝ univ q → a ≤ b → u ∈ Icc a b →
      q u ≤ max (q a) (q b) := by
    intro q a b u hq hab hu
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have : u = a := le_antisymm hu.2 hu.1
      rw [this]; exact le_max_left _ _
    · set α := (b - u) / (b - a)
      set β := (u - a) / (b - a)
      have hα : 0 ≤ α := div_nonneg (by linarith [hu.2]) (by linarith)
      have hβ : 0 ≤ β := div_nonneg (by linarith [hu.1]) (by linarith)
      have hsum : α + β = 1 := by simp only [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hu_eq : α * a + β * b = u := by simp only [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hc := hq.2 (mem_univ a) (mem_univ b) hα hβ hsum
      simp only [smul_eq_mul] at hc
      rw [hu_eq] at hc
      calc q u ≤ α * q a + β * q b := hc
        _ ≤ α * max (q a) (q b) + β * max (q a) (q b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
        _ = max (q a) (q b) := by rw [← add_mul, hsum, one_mul]
  have hdiff : ∀ u : ℝ, Q₁ u - Q₂ u =
      (f'₀ + h - f'₁) * u - (f (x₀ + h) - f'₁ * h + h ^ 2 / 2 - f x₀) := fun u => by
    simp only [Q₁, Q₂]; ring
  split_ifs with hslope
  · exact (min_le_left _ _).trans (hconv_max hQ₁_conv hh.le ht)
  · dsimp only
    set tstar := (f (x₀ + h) - f'₁ * h + h ^ 2 / 2 - f x₀) / (f'₀ + h - f'₁)
    split_ifs with htstar
    · have hcross : Q₁ tstar = Q₂ tstar := by
        have h1 := hdiff tstar
        rw [mul_div_cancel₀ _ hslope, sub_self] at h1
        linarith
      rcases le_total t tstar with hle | hge
      · have h1 := hconv_max hQ₁_conv htstar.1.le ⟨ht.1, hle⟩
        exact (min_le_left _ _).trans (h1.trans (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_max_right _ _)))
      · have h2 := hconv_max hQ₂_conv htstar.2.le ⟨hge, ht.2⟩
        rw [← hcross] at h2
        exact (min_le_right _ _).trans (h2.trans (max_le (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))))
    · have hnot : tstar ≤ 0 ∨ h ≤ tstar := by
        by_contra hcon; push Not at hcon; exact htstar hcon
      have hQ_ord : (∀ u ∈ Icc 0 h, Q₁ u ≤ Q₂ u) ∨ (∀ u ∈ Icc 0 h, Q₂ u ≤ Q₁ u) := by
        have hfac : ∀ u : ℝ, Q₁ u - Q₂ u = (f'₀ + h - f'₁) * (u - tstar) := fun u => by
          rw [hdiff u]; simp only [tstar]; field_simp [hslope]
        rcases hnot with hle0 | hgeh
        · rcases lt_or_gt_of_ne hslope with hneg | hpos
          · left; intro u hu; have := hfac u; nlinarith [hu.1]
          · right; intro u hu; have := hfac u; nlinarith [hu.1]
        · rcases lt_or_gt_of_ne hslope with hneg | hpos
          · right; intro u hu; have := hfac u; nlinarith [hu.2]
          · left; intro u hu; have := hfac u; nlinarith [hu.2]
      rcases hQ_ord with h12 | h21
      · have h1 := hconv_max hQ₁_conv hh.le ht
        have hQh : Q₁ h ≤ Q₂ h := h12 h ⟨hh.le, le_rfl⟩
        exact (min_le_left _ _).trans (h1.trans (max_le (le_max_left _ _) (hQh.trans (le_max_right _ _))))
      · have h2 := hconv_max hQ₂_conv hh.le ht
        have hQ0 : Q₂ 0 ≤ Q₁ 0 := h21 0 ⟨le_rfl, hh.le⟩
        exact (min_le_right _ _).trans (h2.trans (max_le (hQ0.trans (le_max_left _ _)) (le_max_right _ _)))

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
