import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureExpectation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeScalarLimit
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeScalar
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeComplexReduction
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BinaryPosteriorInformation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain

/-! The information integral and the physical tail-spike observation
have the same KL mutual information. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def tailSpikeScalarJoint (β a Δ : ℝ) : Measure (Bool × ℝ) :=
  tailSpikeJoint ((γ).prod γ) (T := {z : ℝ × ℝ | Δ ≤ z.1})
    (measurable_fst measurableSet_Ici) (tailSpikeBackground β Δ) (fun z => a*z.1+z.2)

private theorem tailSpike_real_info_eq {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ in atTop, ∀ a : ℝ,
      jointInformation (tailSpikeScalarJoint β a Δ) =
        ENNReal.ofReal (tailSpikeScalarInformationIntegral β a Δ) ∧
      0 ≤ tailSpikeScalarInformationIntegral β a Δ := by
  filter_upwards [eventually_ge_atTop (3:ℝ),tail_spike_coefficients_eventually hβ₀ hβ₁]
    with Δ hΔ hc
  intro a
  let ρ := tailSpikeBackground β Δ
  let p := standardGaussianTail Δ
  let r := tailSpikePosteriorMass a Δ
  let q := ρ+(1-ρ)*p
  let c := tailSpikeRatio β Δ
  let L := fun y => Real.log (1-c*p+c*r y)
  let F := fun y => (1-r y)*Real.log ((1-r y)/(1-p))
  let μ := tailSpikeScalarOutput a
  let J := tailSpikeScalarJoint β a Δ
  have hΔ₀ : 0 < Δ := by linarith
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : p ≤ 1/2 := by
    have h := standard_gaussian_tail_upper Δ
    rw [max_eq_left hΔ₀.le] at h
    refine h.trans ((Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<1/2)).mp ?_)
    rw [Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),Real.log_one,zero_sub]
    have hs : 9 ≤ Δ^2 := by nlinarith only [hΔ,sq_nonneg (Δ-3)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hq₀ : 0 < q := hρ₀.trans_le (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hρ₁.le) hp₀))
  have hq₁ : q < 1 := by
    dsimp [q]
    nlinarith only [mul_pos (sub_pos.mpr hρ₁) (show 0 < 1-p by linarith)]
  have hArg : Measurable (tailSpikePosteriorArg a Δ) := by unfold tailSpikePosteriorArg; fun_prop
  have hr : Measurable r := standardGaussianTail_measurable.comp hArg
  have hrr (y : ℝ) : 0 ≤ r y ∧ r y ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa only [r,tailSpikePosteriorMass,standardGaussianTail,probReal_univ] using
      (measureReal_mono (μ := γ) (subset_univ (Ici (tailSpikePosteriorArg a Δ y))))
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  letI : IsProbabilityMeasure J := tail_spike_joint_probability ((γ).prod γ)
    (measurable_fst measurableSet_Ici) hρ₀.le hρ₁.le hY
  have hsnd : J.snd = μ := tail_spike_joint_output ((γ).prod γ)
    (measurable_fst measurableSet_Ici) hρ₀.le hρ₁.le hY
  have hT : ((γ).prod γ).real {z : ℝ × ℝ | Δ ≤ z.1} = p := by
    change ((γ).prod γ).real (Prod.fst ⁻¹' Ici Δ) = _
    rw [← map_measureReal_apply measurable_fst measurableSet_Ici, ← Measure.fst, Measure.fst_prod] <;> rfl
  have hqmass : J.fst {true} = ENNReal.ofReal q := by
    have h := tail_spike_gate_probability ((γ).prod γ) (T := {z | Δ ≤ z.1})
      (measurable_fst measurableSet_Ici) hρ₀.le hρ₁.le hY
    rw [hT] at h
    exact h
  let f := fun y => ρ+(1-ρ)*r y
  have hf₀ : Measurable f := measurable_const.add (measurable_const.mul hr)
  have hf (y : ℝ) : f y ∈ Icc (0:ℝ) 1 := by
    have hc := mul_le_mul_of_nonneg_left (hrr y).2 (sub_nonneg.mpr hρ₁.le)
    exact ⟨add_nonneg hρ₀.le (mul_nonneg (sub_nonneg.mpr hρ₁.le) (hrr y).1), by
      dsimp [f]; linarith only [hc]⟩
  have hrow (s : Set ℝ) (hs : MeasurableSet s) :
      J ({true} ×ˢ s) = (μ.withDensity fun y => ENNReal.ofReal (f y)) s :=
    tail_spike_receiver_row a Δ hρ₀.le hρ₁.le hs
  have hinfo := jointInformation_binary_posterior J μ hsnd f hf₀ hf q ⟨hq₀,hq₁⟩ hqmass hrow
  have hc₀ : 0 ≤ c := div_nonneg (sub_nonneg.mpr hρ₁.le) hq₀.le
  obtain ⟨_,_,hsmall,_⟩ := hc
  have hmean : (∫ y, r y ∂μ) = p := tail_spike_posterior_mean a Δ
  obtain ⟨hL,_,_⟩ :=
    tail_spike_background_log_bounds μ r hr hrr (mul_nonneg hc₀ hp₀) hsmall hc₀ hmean rfl
  obtain ⟨hF,_,_⟩ := tail_spike_complement_log_bounds μ r hr hrr hp₀ hp₁ hmean
  have hratio (y : ℝ) : f y/q = 1-c*p+c*r y := by
    change (ρ+(1-ρ)*r y)/q = 1-(1-ρ)/q*p+(1-ρ)/q*r y
    field_simp [hq₀.ne']
    unfold q
    ring
  have hint : Integrable (fun y => f y*Real.log (f y/q)) μ := by
    simp_rw [hratio]
    change Integrable (fun y => f y*L y) μ
    have hLm : Measurable L :=
      Real.measurable_log.comp (measurable_const.add (measurable_const.mul hr))
    refine hL.norm.mono' (hf₀.mul hLm).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro y
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf y).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf y).2
  have hden : 0 < 1-p := by linarith
  have hfactor (y : ℝ) : 1-f y = (1-ρ)*(1-r y) := by unfold f; ring
  have hfactor' : 1-q = (1-ρ)*(1-p) := by unfold q; ring
  have he (y : ℝ) : binaryPosteriorKL (f y) q =
      f y*Real.log (f y/q)+(1-ρ)*F y := by
    unfold binaryPosteriorKL F
    rw [hfactor,hfactor',show (1-ρ)*(1-r y)/((1-ρ)*(1-p)) = (1-r y)/(1-p) by
      field_simp [(sub_pos.mpr hρ₁).ne',hden.ne']]
    ring
  have hsplit : (∫ y, binaryPosteriorKL (f y) q ∂μ) = tailSpikeScalarInformationIntegral β a Δ := by
    simp_rw [he]
    rw [integral_add hint (hF.const_mul (1-ρ))] <;> rfl
  refine ⟨hinfo.trans (congrArg ENNReal.ofReal hsplit),?_⟩
  rw [← hsplit]
  exact integral_nonneg fun y => binaryPosteriorKL_nonneg (hf y) ⟨hq₀,hq₁⟩

/-- The actual complex input and binary gate in the manuscript. -/
noncomputable def tailSpikeComplexAuxiliary (β : ℝ) (P : ℝ≥0) (Δ : ℝ) :
    Measure (Bool × ℂ) :=
  circularAuxInput P (tailSpikeJoint γ (T := Ici Δ) measurableSet_Ici (tailSpikeBackground β Δ) id)

private theorem tailSpikeBackground_le_one {β : ℝ} (hβ : 0 ≤ β) (Δ : ℝ) :
    tailSpikeBackground β Δ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem tailSpikeComplexAuxiliary_probability {β : ℝ} (hβ : 0 ≤ β) (P : ℝ≥0) (Δ : ℝ) :
    IsProbabilityMeasure (tailSpikeComplexAuxiliary β P Δ) := by
  letI : IsProbabilityMeasure (tailSpikeJoint γ (T := Ici Δ) measurableSet_Ici
      (tailSpikeBackground β Δ) id) :=
    tail_spike_joint_probability γ measurableSet_Ici (Real.exp_nonneg _)
      (tailSpikeBackground_le_one hβ Δ) measurable_id
  unfold tailSpikeComplexAuxiliary
  infer_instance

theorem tailSpikeComplexAuxiliary_snd {β : ℝ} (hβ : 0 ≤ β) (P : ℝ≥0) (Δ : ℝ) :
    (tailSpikeComplexAuxiliary β P Δ).snd = circularPowerInput P := by
  letI : IsProbabilityMeasure (tailSpikeJoint γ (T := Ici Δ) measurableSet_Ici
      (tailSpikeBackground β Δ) id) :=
    tail_spike_joint_probability γ measurableSet_Ici (Real.exp_nonneg _)
      (tailSpikeBackground_le_one hβ Δ) measurable_id
  unfold tailSpikeComplexAuxiliary
  apply circularAuxInput_snd
  exact (tail_spike_joint_output γ (T := Ici Δ) measurableSet_Ici
    (ρ := tailSpikeBackground β Δ) (Real.exp_nonneg _) (tailSpikeBackground_le_one hβ Δ)
    measurable_id).trans Measure.map_id

theorem tailSpikeComplexAuxiliary_fixedGain {β : ℝ} (hβ : 0 ≤ β)
    (P : ℝ≥0) (Δ : ℝ) (g : ℂ) :
    jointInformation (fixedGainJointKernel (tailSpikeComplexAuxiliary β P Δ) g) =
      jointInformation (tailSpikeScalarJoint β (‖g‖*Real.sqrt (P:ℝ)) Δ) := by
  letI : IsProbabilityMeasure (tailSpikeJoint γ (T := Ici Δ) measurableSet_Ici
      (tailSpikeBackground β Δ) id) :=
    tail_spike_joint_probability γ measurableSet_Ici (Real.exp_nonneg _)
      (tailSpikeBackground_le_one hβ Δ) measurable_id
  rw [tailSpikeComplexAuxiliary,circularAuxInput_fixedGain,
    tail_spike_scalar_receiver _ Δ (ρ := tailSpikeBackground β Δ) (Real.exp_nonneg _)
      (tailSpikeBackground_le_one hβ Δ)] <;> rfl

noncomputable def tailSpikeGainInformation (β : ℝ) (P : ℝ≥0) (Δ s : ℝ) : ℝ :=
  (jointInformation (tailSpikeScalarJoint β (Real.sqrt s * Real.sqrt (P:ℝ)) Δ)).toReal

theorem tailSpikeGainInformation_measurable {β : ℝ} (hβ : 0 ≤ β) (P : ℝ≥0) (Δ : ℝ) :
    Measurable (tailSpikeGainInformation β P Δ) := by
  let X := tailSpikeComplexAuxiliary β P Δ
  letI : IsProbabilityMeasure X := tailSpikeComplexAuxiliary_probability hβ P Δ
  let K := fixedGainJointKernel X
  have hmeas : Measurable (fun g => jointInformation (K g)) := by
    let Q := K.fst ×ₖ K.snd
    have h := DirtyPaperWiretapCapacity.measurable_messageKernelKL K Q
    have he (g : ℂ) : jointInformation (K g) = klDiv (K g) (Q g) := by
      rw [jointInformation,show Q = K.fst ×ₖ K.snd from rfl,Kernel.prod_apply] <;> rfl
    simp_rw [he]
    exact h
  have h := ENNReal.measurable_toReal.comp (hmeas.comp
    (Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable))
  convert h using 1
  funext s
  change (jointInformation (tailSpikeScalarJoint β (Real.sqrt s*Real.sqrt (P:ℝ)) Δ)).toReal =
    (jointInformation (fixedGainJointKernel X (Real.sqrt s : ℂ))).toReal
  rw [tailSpikeComplexAuxiliary_fixedGain hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)]

private theorem tailSpike_gain_integral_value {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (P : ℝ≥0) :
    ∀ᶠ Δ in atTop, ∀ s,
      tailSpikeGainInformation β P Δ s =
        tailSpikeScalarInformationIntegral β (Real.sqrt s * Real.sqrt (P:ℝ)) Δ := by
  filter_upwards [tailSpike_real_info_eq hβ₀ hβ₁] with Δ h s
  obtain ⟨he,hn⟩ := h (Real.sqrt s * Real.sqrt (P:ℝ))
  rw [tailSpikeGainInformation,he,ENNReal.toReal_ofReal hn]

/-- A fixed nonnegative squared gain has the exact normalized
positive-part information limit. -/
theorem tailSpikeGainInformation_limit {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (P : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun Δ => tailSpikeGainInformation β P Δ s/tailSpikeNormalizer Δ) atTop
      (𝓝 (max (β-(1+(P:ℝ)*s)⁻¹) 0)) := by
  have ha : 0 ≤ Real.sqrt s*Real.sqrt (P:ℝ) := by positivity
  have h := tailSpikeScalarInformationIntegral_limit hβ₀ hβ₁ ha
  rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (show 0 ≤ (P:ℝ) from P.property), mul_comm s (P:ℝ)] at h
  refine h.congr' ?_
  filter_upwards [tailSpike_gain_integral_value hβ₀ hβ₁ P] with Δ he
  rw [he]

/-- The fixed-gain estimates are uniform over all nonnegative gains. -/
theorem tailSpikeGainInformation_uniform {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (P : ℝ≥0) :
    ∀ᶠ Δ in atTop, ∀ s ≥ 0, 0 ≤ tailSpikeGainInformation β P Δ s/tailSpikeNormalizer Δ ∧
      tailSpikeGainInformation β P Δ s/tailSpikeNormalizer Δ ≤ β+1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tailSpike_gain_integral_value hβ₀ hβ₁ P,
    tailSpikeScalarInformationIntegral_upper hβ₀ hβ₁] with Δ hΔ he hu
  intro s _
  refine ⟨div_nonneg ENNReal.toReal_nonneg (tailSpikeNormalizer_pos hΔ).le,?_⟩
  rw [he]
  exact hu _ (by positivity)

/-- The actual fading information equals the averaged scalar Gaussian
information for all sufficiently large thresholds. -/
theorem tailSpikeFading_information {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (P : ℝ≥0)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᶠ Δ in atTop, fadingAuxiliaryInformation μ (tailSpikeComplexAuxiliary β P Δ) =
      ENNReal.ofReal (∫ s, tailSpikeGainInformation β P Δ s ∂μ.map (fun g : ℂ => ‖g‖^2)) := by
  let σ := μ.map (fun g : ℂ => ‖g‖^2)
  have hmap : Measurable (fun g : ℂ => ‖g‖^2) := by fun_prop
  letI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff hmap.aemeasurable measurableSet_Ici).mpr (.of_forall fun g => sq_nonneg ‖g‖)
  filter_upwards [eventually_gt_atTop (0:ℝ),tailSpike_real_info_eq hβ₀ hβ₁,
    tailSpikeGainInformation_uniform hβ₀ hβ₁ P] with Δ hΔ hreal hu
  let X := tailSpikeComplexAuxiliary β P Δ
  letI : IsProbabilityMeasure X := tailSpikeComplexAuxiliary_probability hβ₀.le P Δ
  let f := tailSpikeGainInformation β P Δ
  have hf := tailSpikeGainInformation_measurable hβ₀.le P Δ
  have hpos (s : ℝ) : 0 ≤ f s := ENNReal.toReal_nonneg
  have hfi : Integrable f σ := by
    refine (integrable_const ((β+1)*tailSpikeNormalizer Δ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (hpos s)]
    exact (div_le_iff₀ (tailSpikeNormalizer_pos hΔ)).mp (hu s h).2
  change fadingAuxiliaryInformation μ X = ENNReal.ofReal (∫ s, f s ∂σ)
  have hmf : Measurable (fun s => ENNReal.ofReal (f s)) := ENNReal.measurable_ofReal.comp hf
  rw [fadingAuxiliaryInformation_eq_lintegral,
    ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hpos)]
  refine Eq.trans ?_ (lintegral_map (μ := μ) hmf hmap).symm
  apply lintegral_congr
  intro g
  have he := (hreal (‖g‖*Real.sqrt (P:ℝ))).1
  have hn := (hreal (‖g‖*Real.sqrt (P:ℝ))).2
  rw [tailSpikeComplexAuxiliary_fixedGain hβ₀.le,he]
  change _ = ENNReal.ofReal (tailSpikeGainInformation β P Δ (‖g‖^2))
  rw [tailSpikeGainInformation,Real.sqrt_sq (norm_nonneg _),he,ENNReal.toReal_ofReal hn]

/-- The actual binary Gaussian tail gate strictly favors receiver 2
under the printed weighted survival test at the chosen threshold. -/
theorem physical_tailSpike_advantage (P : ℝ≥0) (hP : 0 < P) {a : ℝ} (ha : 0 < a)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : let σ₁ := μ₁.map (fun g : ℂ => ‖g‖^2)
         let σ₂ := μ₂.map (fun g : ℂ => ‖g‖^2)
         0 < ∫ t in Ioi a, ((P:ℝ)/(1+(P:ℝ)*t)^2)*(σ₂.real (Ioi t)-σ₁.real (Ioi t))) :
    ∀ᶠ Δ in atTop,
      let X := tailSpikeComplexAuxiliary (1+(P:ℝ)*a)⁻¹ P Δ
      fadingAuxiliaryInformation μ₁ X < fadingAuxiliaryInformation μ₂ X := by
  let β := (1+(P:ℝ)*a)⁻¹
  let gain := fun g : ℂ => ‖g‖^2
  let σ₁ := μ₁.map gain
  let σ₂ := μ₂.map gain
  have hP' : 0 < (P:ℝ) := NNReal.coe_pos.mpr hP
  have hβ₀ : 0 < β := by dsimp [β]; positivity
  have hβ₁ : β < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos hP' ha])
  have hg : Measurable gain := by dsimp [gain]; fun_prop
  letI : IsProbabilityMeasure σ₁ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure σ₂ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hσ₁ : ∀ᵐ s ∂σ₁, 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun g => sq_nonneg ‖g‖)
  have hσ₂ : ∀ᵐ s ∂σ₂, 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun g => sq_nonneg ‖g‖)
  have hdiff := tailSpike_average_strict (tailSpikeGainInformation β P) σ₁ σ₂ hσ₁ hσ₂ hP' ha h
    (tailSpikeGainInformation_measurable hβ₀.le P)
    (tailSpikeGainInformation_uniform hβ₀ hβ₁ P)
    (fun _ hs => tailSpikeGainInformation_limit hβ₀ hβ₁ P hs)
  filter_upwards [hdiff,tailSpikeFading_information hβ₀ hβ₁ P μ₁,
    tailSpikeFading_information hβ₀ hβ₁ P μ₂] with Δ hd h₁ h₂
  dsimp only
  rw [h₁,h₂]
  have hn : 0 ≤ ∫ s, tailSpikeGainInformation β P Δ s ∂σ₁ :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_lt_ofReal_iff (hn.trans_lt hd)).mpr hd

/-- The physical tail gate gives a positive weak-user rate on the
single-letter Gaussian-input sum face. -/
theorem physical_tailSpike_positive_polygon
    (P : ℝ≥0) (hP : 0 < P) {a : ℝ} (ha : 0 < a)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hI₁ : Integrable id (μ₁.map (fun g : ℂ => ‖g‖^2)))
    (horder : ∀ t > 0,
      (∫ s, min s t ∂μ₂.map (fun g : ℂ => ‖g‖^2)) ≤
      ∫ s, min s t ∂μ₁.map (fun g : ℂ => ‖g‖^2))
    (htest : 0 < ∫ t in Ioi a, ((P:ℝ)/(1+(P:ℝ)*t)^2)*
      ((μ₂.map (fun g : ℂ => ‖g‖^2)).real (Ioi t)-(μ₁.map (fun g : ℂ => ‖g‖^2)).real (Ioi t))) :
    ∃ Δ > 0, ∃ (ν : Measure Bool) (κ : Kernel Bool ℂ) (R₁ R₂ : ℝ),
      IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧
      ν ⊗ₘ κ = tailSpikeComplexAuxiliary (1+(P:ℝ)*a)⁻¹ P Δ ∧
      κ ∘ₘ ν = circularPowerInput P ∧ 0 ≤ R₁ ∧ 0 < R₂ ∧
      R₁+R₂ = (∫ s, Real.log (1+s*(P : ℝ)) ∂μ₁.map (fun h : ℂ => ‖h‖^2)) ∧
      ENNReal.ofReal R₂ ≤ fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) ∧
      ENNReal.ofReal (R₁+R₂) ≤
        fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))) ∧
      ENNReal.ofReal (R₁+R₂) ≤
        fadingConditionalInformation μ₁ ν κ + fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) := by
  let β := (1+(P:ℝ)*a)⁻¹
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  obtain ⟨Δ,hbetter,hΔ⟩ :=
    ((physical_tailSpike_advantage P hP ha μ₁ μ₂ htest).and (eventually_gt_atTop (0:ℝ))).exists
  let X := tailSpikeComplexAuxiliary β P Δ
  letI : IsProbabilityMeasure X := tailSpikeComplexAuxiliary_probability hβ P Δ
  let ν := X.fst
  let κ := X.condKernel
  have hx : ν ⊗ₘ κ = X := X.disintegrate κ
  have hνκ : κ ∘ₘ ν = circularPowerInput P := by
    rw [← Measure.snd_compProd,hx,tailSpikeComplexAuxiliary_snd hβ]
  have hsq (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun g : ℂ => ‖g‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun g => sq_nonneg ‖g‖)
  letI (μ : Measure ℂ) [IsProbabilityMeasure μ] :
      IsProbabilityMeasure (μ.map (fun g : ℂ => ‖g‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hI₂ := (integrable_and_mean_of_truncation_order _ _ (hsq μ₁) (hsq μ₂) hI₁ horder).1
  have hcmp : fadingAuxiliaryInformation μ₂ ((circularPowerInput P).map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ₁ ((circularPowerInput P).map (fun x => (x,x))) := by
    rw [circularPowerInput_coherent P μ₂ hI₂, circularPowerInput_coherent P μ₁ hI₁]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hi₁,he₁⟩ := gaussian_gain_curvature_expectation _ hI₁ (hsq μ₁) P.property
    obtain ⟨hi₂,he₂⟩ := gaussian_gain_curvature_expectation _ hI₂ (hsq μ₂) P.property
    simp_rw [mul_comm _ (P : ℝ)]
    refine he₂.le.trans (le_trans ?_ he₁.symm.le)
    apply integral_mono_ae hi₂ hi₁
    have htpos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [htpos] with t ht
    exact mul_le_mul_of_nonneg_left (horder t ht) (by positivity)
  rw [← hνκ] at hcmp
  change fadingAuxiliaryInformation μ₁ X < fadingAuxiliaryInformation μ₂ X at hbetter
  rw [← hx] at hbetter
  obtain ⟨R₁,R₂,hr₁,hr₂,_,hface,hw,ht,hs⟩ :=
    circular_auxiliary_sumFace ν κ μ₁ μ₂ hI₁ P hνκ hcmp hbetter
  exact ⟨Δ,hΔ,ν,κ,R₁,R₂,inferInstance,inferInstance,hx,hνκ,hr₁,hr₂,hface,hw,ht,hs⟩

open Lean in
run_cmd do
  for result in #[``tailSpikeComplexAuxiliary_probability, ``tailSpikeComplexAuxiliary_snd,
      ``tailSpikeComplexAuxiliary_fixedGain, ``tailSpikeGainInformation_measurable,
      ``tailSpikeGainInformation_limit, ``tailSpikeGainInformation_uniform,
      ``tailSpikeFading_information, ``physical_tailSpike_advantage,
      ``physical_tailSpike_positive_polygon] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
